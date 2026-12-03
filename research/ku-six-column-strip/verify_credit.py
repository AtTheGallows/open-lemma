"""Check a strip potential certificate directly against Ku's length-six segments."""
import sys
from functools import lru_cache
from itertools import combinations
from pathlib import Path

POTENTIAL = {int(s): int(v) for s, v in (line.split() for line in Path(sys.argv[1]).read_text().splitlines())}
START = int(sys.argv[2])
LIMIT = int(sys.argv[3])
ROW = [m for m in range(64) if m.bit_count() >= 2]
LIGHT = [m for m in ROW if m.bit_count() == 2]

def encode(rows):
    n = 0
    for r in rows:
        n = ((n << 6) | r) & ((1 << 30) - 1)
    return n

def decode(n):
    return [(n >> shift) & 63 for shift in (24,18,12,6,0)]

# The six verticals and two diagonals which end in the appended row.
LINES = [([x] * 5, x) for x in range(6)] + [(list(range(5)), 5), (list(range(5,0,-1)), 0)]
@lru_cache(None)
def forced(n):
    rows = decode(n)
    mask = 0
    for cols, end in LINES:
        hits = sum((row >> x) & 1 for row, x in zip(rows, cols))
        if hits == 0:
            return None
        if hits == 1:
            mask |= 1 << end
    return mask

def verify_state(n, v):
    assert v <= LIMIT
    if forced(n) is not None:
        assert POTENTIAL.get(n, 0) >= v, (n, v)

def visit_seed(rows, count):
    if len(rows) == 6:
        # Check the two diagonal lines separately. The six columns already have two.
        if all(sum((r >> x) & 1 for r, x in zip(rows, xs)) >= 2 for xs in (range(6), range(5,-1,-1))):
            verify_state(encode(rows[-5:]), START)
        return
    for m in LIGHT:
        new_count = [v + ((m >> i) & 1) for i, v in enumerate(count)]
        if all(v <= 2 and v + 5 - len(rows) >= 2 for v in new_count):
            visit_seed(rows + [m], new_count)

visit_seed([], [0]*6)
tight = {}
for state, credit in POTENTIAL.items():
    mask = forced(state)
    assert mask is not None and 0 < credit <= LIMIT
    edges = []
    for row in ROW:
        if (row & mask) != mask:
            continue
        new_credit = credit + 1 - 7*(row.bit_count()-2)
        if new_credit <= 0:
            continue
        dest = ((state<<6) | row) & ((1<<30)-1)
        verify_state(dest, new_credit)
        if POTENTIAL.get(dest) == new_credit:
            edges.append(dest)
    tight[state] = edges

print('independently verified',len(POTENTIAL),'potentials; terminal bound',LIMIT,flush=True)
# A directed cycle of tight edges attains the asymptotic strip bound.
colour = {}
stack = []
def visit(s):
    colour[s] = 1
    stack.append(s)
    for t in tight[s]:
        if colour.get(t) == 1:
            cycle = stack[stack.index(t):]
            rows = [v & 63 for v in cycle]
            for i in range(len(rows)):
                six = [rows[(i+j) % len(rows)] for j in range(6)]
                for cols, end in LINES:
                    assert sum((r>>x)&1 for r,x in zip(six, cols+[end])) >= 2
            assert 7*sum(r.bit_count()-2 for r in rows) == len(rows)
            print('attaining periodic rows', rows,flush=True)
            return True
        if not colour.get(t) and visit(t): return True
    stack.pop()
    colour[s] = 2
    return False
if not any(visit(s) for s in tight if not colour.get(s)):
    print('no tight cycle')
