"""Observe the 17-state machine using only its sequence of head moves."""

from argparse import ArgumentParser
from itertools import product

from simulate import Machine


# Columns L,R. The memory is the longest suffix matching a proper prefix of LRLR.
NEXT = ((1, 0), (1, 2), (3, 0), (1, 2))


def observe(state, direction):
    if direction not in ('L', 'R') or not 0 <= state < 4:
        raise ValueError('expected observer state 0..3 and direction L or R')
    right = direction == 'R'
    return NEXT[state][right], state == 3 and right


def moves(machine, steps):
    if steps < 0:
        raise ValueError('expected a nonnegative step count')
    for _ in range(steps):
        yield machine.step()


def first_alarm(directions):
    state = 0
    for time, direction in enumerate(directions, 1):
        state, alarm = observe(state, direction)
        if alarm:
            return time
    return None


def unused_reachable(table, state, word):
    """Return edges that could still fire after staying quiet on the prefix."""
    used = set()
    for right in word:
        edge = 2*state + right
        used.add(edge)
        state = table[edge]
    todo = [state]
    seen = {state}
    while todo:
        q = todo.pop()
        for dest in table[2*q:2*q+2]:
            if dest not in seen:
                seen.add(dest)
                todo.append(dest)
    return {2*q + b for q in seen for b in range(2)} - used


def three_state_check():
    """Independent finite check of all 3^6 tables and three start states."""
    word = tuple(d == 'R' for d in moves(Machine(), 122))
    count = 0
    for table in product(range(3), repeat=6):
        for state in range(3):
            if unused_reachable(table, state, word):
                raise AssertionError((table, state))
            count += 1
    # A 3-state observer can stay quiet through step 121 and trip on step 122.
    table = (0, 1, 2, 1, 1, 0)
    if 0 not in unused_reachable(table, 0, word[:121]):
        raise AssertionError('sharpness witness failed')
    return count


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('steps', nargs='?', default=10000, type=int)
    parser.add_argument('--check', action='store_true', help='check 3-state observer lower bound')
    parser.add_argument('--pair', type=int, nargs=2, metavar=('P', 'Q'),
                        help='start a separate diagnostic at B(P,Q)')
    args = parser.parse_args()
    if args.steps < 0:
        parser.error('expected a nonnegative step count')
    if args.check:
        print('checked', three_state_check(), 'tables with start state')
    try:
        m = Machine.at_pair(*args.pair) if args.pair else Machine()
    except ValueError as exc:
        parser.error(str(exc))
    if args.pair:
        print("Isolated diagnostic. No conclusion about Goldbach.")
    time = first_alarm(moves(m, args.steps))
    if time is not None:
        print('first alarm', time)
        if not args.pair:
            print('corresponding 18-state E1 halt', time-3)
    else:
        print('no alarm in the first', args.steps, 'moves')


if __name__ == '__main__':
    main()
