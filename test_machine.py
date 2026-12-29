"""Independent checks of the public table, Lean models, observer and examples."""

from itertools import product
import json
from math import isqrt
from pathlib import Path
import re
import unittest

from observe import first_alarm, moves, observe, three_state_check
from simulate import (
    CODE, ROWS, STATES, TABLE, Machine, checkpoint, observations, replay, report, signal,
)

ROOT = Path(__file__).resolve().parent
LOOP = (ROOT / "GoldbachBlankLoop.lean").read_text(encoding="utf-8")
RELATIVE = (ROOT / "GoldbachLoopRelative.lean").read_text(encoding="utf-8")
SPEC = json.loads((ROOT / "machine.json").read_text(encoding="utf-8"))


def relative_table():
    """Parse Lean's numbered relative table, independently of the Python rows."""
    move = r"\((true|false), (true|false), (\d+)\)"
    rows = re.findall(rf"^  \| (\d+|_) => \({move}, {move}\)$", RELATIVE, re.M)
    if [row[0] for row in rows] != [*map(str, range(16)), "_"]:
        raise ValueError("missing or reordered Fin 17 rows")

    def parse(write, direction, dest):
        return int(write == "true"), 1 if direction == "true" else -1, int(dest)

    return [(parse(*row[1:4]), parse(*row[4:])) for row in rows]


def prime(n):
    """This arithmetic oracle is only used to check the tests."""
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


class Tables(unittest.TestCase):
    def test_spec_and_seed(self):
        self.assertEqual(SPEC["alphabet"], [0, 1])
        self.assertEqual(SPEC["blank"], 0)
        self.assertEqual((SPEC["start_state"], SPEC["head"], SPEC["ones"]), ("A", 0, []))
        self.assertEqual(Machine(), Machine("A", 0, set(), 0))
        self.assertEqual(STATES, "ABCDFGHIJKLMNOPQR")
        self.assertEqual(set(ROWS), set(STATES))
        self.assertEqual(SPEC["rows"], {s: list(row) for s, row in ROWS.items()})
        self.assertEqual(len(TABLE), 34)
        for row in ROWS.values():
            for op in row:
                self.assertRegex(op, r"^[01][LR][A-DF-R]$")

    def test_physical(self):
        self.assertIn("def seed : Config := ⟨.A,0,fun _ => false⟩", LOOP)
        rows = re.findall(
            r"\| \.([A-R]), (true|false) => \((true|false), (true|false), \.([A-R])\)",
            LOOP)
        self.assertEqual(len(rows), 34)
        self.assertEqual({
            (s, int(b == "true")): (int(w == "true"), 1 if r == "true" else -1, to)
            for s, b, w, r, to in rows
        }, TABLE)

    def test_reference_merge(self):
        base = (ROOT / "GoldbachBlank.lean").read_text(encoding="utf-8")
        rows = re.findall(
            r"\| \.([A-R]), (true|false) => (none|some ⟨(true|false), \.(left|right), \.([A-R])⟩)",
            base)
        self.assertEqual(len(rows), 36)
        self.assertEqual([(s, b) for s, b, op, *_ in rows if op == "none"], [("E", "true")])
        self.assertEqual({
            (s, int(b == "true")): (int(w == "true"), 1 if d == "right" else -1,
                                    "M" if to == "E" else to)
            for s, b, _, w, d, to in rows if s != "E"
        }, TABLE)

    def test_relative(self):
        labels = re.findall(r"^  \| \.([A-R]) => (\d+)$", RELATIVE, re.M)
        self.assertEqual(labels, [(s, str(i)) for i, s in enumerate(STATES)])
        rows = relative_table()
        self.assertEqual({
            (STATES[i], bit): (op[0], op[1], STATES[op[2]])
            for i, row in enumerate(rows) for bit, op in enumerate(row)
        }, TABLE)

    def test_documents(self):
        for filename in ("README.md", "README.zh-CN.md"):
            doc = (ROOT / filename).read_text(encoding="utf-8")
            self.assertIn(CODE, doc)
            for link in re.findall(r"\]\(([^()]+)\)", doc):
                if not link.startswith("https://"):
                    self.assertTrue((ROOT / link.split("#")[0]).is_file(), link)

    def test_sources(self):
        self.assertFalse(json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"])
        for path in ROOT.glob("*.lean"):
            self.assertNotRegex(path.read_text(encoding="utf-8"),
                                r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b")


class Runs(unittest.TestCase):
    def test_independent_relative_replay(self):
        rows = relative_table()
        for m, count in [(Machine(), 10000), (Machine.at_pair(8, 3), 1000)]:
            state, ones = STATES.index(m.state), {x-m.head for x in m.ones}
            for _ in range(count):
                self.assertEqual((STATES[state], ones), (m.state, {x-m.head for x in m.ones}))
                write, shift, state = rows[state][int(0 in ones)]
                if write:
                    ones.add(0)
                else:
                    ones.discard(0)
                ones = {x-shift for x in ones}
                self.assertEqual(m.step(), "R" if shift == 1 else "L")

    def test_blank(self):
        m = Machine()
        self.assertEqual(list(replay(m, 14, 1686)), [
            (58, (3, 3)), (136, (5, 3)), (312, (7, 3)), (674, (9, 3)),
            (1049, (8, 4)), (1228, (7, 5)), (1686, (11, 3)),
        ])
        self.assertIsNone(report(m))
        self.assertEqual(m.steps, 1686)
        self.assertEqual(list(replay(Machine(), 20, 8332))[-1], (8332, (17, 3)))

    def test_coverage(self):
        m, first = Machine(), {}
        for t in range(1025):
            first.setdefault((m.state, int(m.head in m.ones)), t)
            m.step()
            if m.steps == 58:
                self.assertEqual(m, Machine("B", 4, {0, 1, 5, 6, 7}, 58))
        self.assertEqual(set(first), set(TABLE))
        self.assertEqual(first["D", 1], 1024)

    def test_odd_diagnostic(self):
        m = Machine.at_pair(8, 3)
        self.assertEqual(list(replay(m, limit=942, diagnostic=True)), [
            (0, (8, 3)), (179, (7, 4)), (533, (5, 6)), (747, (3, 8)),
            (941, (1, 10)), (942, None),
        ])
        self.assertEqual(m, Machine("M", 1, {0, 1} | set(range(3, 13)), 942))
        self.assertEqual(report(m), 11)
        before = m.configuration()
        self.assertEqual(m.step(), "R")
        self.assertEqual(m.state, "B")
        self.assertIsNone(report(m))
        self.assertEqual(m.step(), "L")
        self.assertEqual(m.configuration(), before)
        self.assertEqual(report(m), 11)

    def test_first_repeat(self):
        m = Machine.at_pair(8, 3)
        absolute, relative = {}, {}
        for t in range(946):
            cfg = m.configuration()
            view = (m.state, frozenset(x-m.head for x in m.ones))
            if t < 943:
                self.assertNotIn(cfg, absolute)
                self.assertNotIn(view, relative)
            else:
                self.assertEqual(absolute[cfg], t-2)
                self.assertEqual(relative[view], t-2)
            absolute[cfg] = relative[view] = t
            m.step()

    def test_skipping_a_solution(self):
        m = Machine.at_pair(3, 9)
        self.assertEqual(list(replay(m, diagnostic=True))[-1], (389, None))
        self.assertEqual(report(m), 12)

    def test_boundary(self):
        for q in range(3, 70):
            m = Machine.at_pair(1, q)
            before = m.configuration()
            self.assertFalse(signal(m))
            self.assertEqual(m.step(), "L")
            self.assertTrue(signal(m))
            self.assertEqual(report(m), q+1 if q >= 5 else None)
            self.assertEqual(m.step(), "R")
            self.assertEqual(m.configuration(), before)

    def test_324_pairs(self):
        for p in range(3, 21):
            for q in range(3, 21):
                with self.subTest(p=p, q=q):
                    m = Machine.at_pair(p, q)
                    path = observations(m, 50000)
                    self.assertEqual(next(path), (0, (p, q)))
                    if not prime(p):
                        expected = p-1, q+1
                    elif not prime(q):
                        expected = p-2, q+2
                    else:
                        expected = p+q-1, 3
                    self.assertEqual(next(path)[1], expected)
                    self.assertEqual(m.configuration(), Machine.at_pair(*expected).configuration())

    def test_incomplete_words(self):
        m = Machine.at_pair(7, 5)
        m.ones.add(-2)
        self.assertIsNone(checkpoint(m))
        m = Machine.at_pair(1, 10)
        m.step()
        m.ones.add(100)
        self.assertTrue(signal(m))
        self.assertIsNone(report(m))

    def test_bad_input(self):
        for p, q in [(0, 3), (2, 3), (5, 2)]:
            with self.assertRaises(ValueError):
                Machine.at_pair(p, q)
        for m, n in [(Machine(), 4), (Machine(), 9), (Machine("B"), 6)]:
            with self.assertRaises(ValueError):
                list(replay(m, n))
        with self.assertRaises(ValueError):
            list(replay(Machine(), diagnostic=True))
        with self.assertRaises(ValueError):
            list(observations(Machine(), -1))

    def test_observer_timeout(self):
        m = Machine()
        with self.assertRaises(TimeoutError):
            list(replay(m, 6, 57))
        self.assertEqual(m.steps, 57)
        m.step()
        self.assertEqual(checkpoint(m), (3, 3))


class Motion(unittest.TestCase):
    def test_local_criterion(self):
        # Every possible five-cell window, plus distant cells to check preservation.
        for state, pattern in product(STATES, range(32)):
            ones = {i-2 for i in range(5) if pattern & (1 << i)} | {-11, 13}
            m = Machine(state, 0, ones)
            before = m.configuration()
            word = m.step() + m.step()
            returned = before == m.configuration()
            word += m.step() + m.step()
            self.assertEqual(returned, word in ("LRLR", "RLRL"))

    def test_moves(self):
        self.assertIsNone(first_alarm(moves(Machine(), 10000)))
        self.assertEqual(first_alarm(moves(Machine.at_pair(8, 3), 945)), 945)
        self.assertEqual(first_alarm(moves(Machine.at_pair(3, 9), 392)), 392)
        with self.assertRaises(ValueError):
            first_alarm(moves(Machine(), -1))
        with self.assertRaises(ValueError):
            observe(0, "X")

    def test_prefix(self):
        doc = (ROOT / "GoldbachBlankObserver.lean").read_text(encoding="utf-8")
        sample = re.search(r'def sample : List Bool := "([LR]+)"', doc).group(1)
        self.assertEqual(sample, "".join(moves(Machine(), 122)))
        self.assertEqual(len({sample[i:i+3] for i in range(75)}), 8)

    def test_automaton(self):
        for n in range(11):
            for word in product("LR", repeat=n):
                first = "".join(word).find("LRLR")
                self.assertEqual(first_alarm(word), None if first < 0 else first+4)

    def test_minimality(self):
        self.assertEqual(three_state_check(), 2187)
        q, alarms = 0, []
        for i, direction in enumerate(moves(Machine(), 122), start=1):
            if q == 0 and direction == "L":
                alarms.append(i)
            q = (0, 1, 2, 1, 1, 0)[2*q + (direction == "R")]
        self.assertEqual(alarms, [122])


if __name__ == "__main__":
    unittest.main()
