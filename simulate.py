"""Replay the 17-state binary Turing machine on a two-way infinite tape.

Every step has a defined transition. The command-line observer can stop
on a checkpoint, a cycle signal, or a time limit. It never changes the run.
"""

import argparse
from collections.abc import Iterator
from dataclasses import dataclass, field

STATES = "ABCDFGHIJKLMNOPQR"
CODE = (
    "1RK1RA_0LM0RB_1LB0RC_1RO1LO_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RR_"
    "0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LQ1RM_0LJ1LP_0LP1LQ_1LP1RC"
)
ROWS = {s: (row[:3], row[3:]) for s, row in zip(STATES, CODE.split("_"), strict=True)}
TABLE = {
    (s, bit): (int(op[0]), {"L": -1, "R": 1}[op[1]], op[2])
    for s, row in ROWS.items()
    for bit, op in enumerate(row)
}


@dataclass
class Machine:
    """At any finite time from a finite input, only finitely many cells are 1."""

    state: str = "A"
    head: int = 0
    ones: set[int] = field(default_factory=set)
    steps: int = 0

    def configuration(self) -> tuple[str, int, frozenset[int]]:
        """Exact state, absolute head position and tape. Time is excluded."""
        return self.state, self.head, frozenset(self.ones)

    def step(self) -> str:
        """Execute one table entry and return only the direction to the observer."""
        write, move, self.state = TABLE[self.state, self.head in self.ones]
        if write:
            self.ones.add(self.head)
        else:
            self.ones.discard(self.head)
        self.head += move
        self.steps += 1
        return "R" if move == 1 else "L"

    @classmethod
    def at_pair(cls, p: int, q: int) -> "Machine":
        """Separate diagnostic input. The equivalence assumes the blank start."""
        if (p != 1 and p < 3) or q < 3:
            raise ValueError("expected p = 1 or p >= 3, and q >= 3")
        return cls("B", p+1, {0, 1} | set(range(p+2, p+2+q)))


def checkpoint(m: Machine) -> tuple[int, int] | None:
    """Recognize the entire word 11 0^p 1^q with B on the last zero."""
    if m.state != "B" or m.head in m.ones or len(m.ones) < 5:
        return None
    left = min(m.ones)
    p, q = m.head-left-1, len(m.ones)-2
    if (p == 1 or p >= 3) and left+1 in m.ones and all(
            m.head+i in m.ones for i in range(1, q+1)):
        return p, q
    return None


def signal(m: Machine) -> bool:
    """M over 1 with right neighbor 0 implies a two-cycle on any tape."""
    return m.state == "M" and m.head in m.ones and m.head+1 not in m.ones


def report(m: Machine) -> int | None:
    """Read the signal tape. Its arithmetic meaning requires the blank start."""
    if not signal(m) or len(m.ones) < 7:
        return None
    n = len(m.ones)-1
    expected = {m.head-1, m.head} | set(range(m.head+2, m.head+n+1))
    return n if m.ones == expected else None


def observations(m: Machine, limit: int) -> Iterator[tuple[int, tuple[int, int] | None]]:
    """Yield checkpoints until a signal (None) or an observer timeout."""
    if limit < 0:
        raise ValueError("expected a nonnegative step limit")
    end = m.steps + limit
    while True:
        if signal(m):
            yield m.steps, None
            return
        if point := checkpoint(m):
            yield m.steps, point
        if m.steps == end:
            raise TimeoutError(f"observer limit reached at step {end}, no verdict")
        m.step()


def replay(m: Machine, target: int = 14, limit: int = 20_000_000,
           *, diagnostic: bool = False) -> Iterator[tuple[int, tuple[int, int] | None]]:
    """Follow a single run until target entry, cycle signal or timeout."""
    if diagnostic:
        point = checkpoint(m)
        if point is None:
            raise ValueError("expected an isolated pair")
        target = sum(point)+1
    elif m != Machine() or target < 6 or target % 2:
        raise ValueError("expected a blank start and an even target >= 6")
    for t, point in observations(m, limit):
        yield t, point
        if point is None or sum(point) >= target:
            return


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("target", nargs="?", type=int, default=14,
                       help="stop observing on entry to this even sum (default 14)")
    group.add_argument("--pair", type=int, nargs=2, metavar=("P", "Q"),
                       help="start a separate diagnostic at B(P,Q)")
    parser.add_argument("--limit", type=int, default=20_000_000,
                        help="maximum transitions to observe (default 20000000)")
    args = parser.parse_args()
    try:
        m = Machine.at_pair(*args.pair) if args.pair else Machine()
        print("Isolated diagnostic. No conclusion about Goldbach." if args.pair else
              "Blank tape, state A, head at 0.")
        for t, point in replay(m, args.target, args.limit, diagnostic=bool(args.pair)):
            if point is None:
                print(f"{t:>10}   M over 10 at coordinate {m.head}. Period two.")
                if (n := report(m)) is not None:
                    label = "Diagnostic output" if args.pair else "Least counterexample"
                    print(f"{label} = {n}")
                print("Only the observer stopped. The machine keeps cycling.")
                return
            p, q = point
            print(f"{t:>10}   {p:>4} + {q:<4} = {p+q}")
        print("Observer stopped on entry to a sum. The machine is still running.")
    except (ValueError, TimeoutError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
