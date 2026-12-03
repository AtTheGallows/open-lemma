"""Run beside verify_credit.py, cert-nonnegative.txt and verify-credit.log."""
from pathlib import Path
from functools import cache
import ast
import sys

# The independent verifier first checks every seed and every transition of
# the integral potential. Reuse the tight graph it already constructed.
sys.argv = ["verify_credit.py", "cert-nonnegative.txt", "7", "11"]
import verify_credit as checked

tight = checked.tight
potential = checked.POTENTIAL
rows = ast.literal_eval(Path("verify-credit.log").read_text().split("attaining periodic rows ")[1])
period = len(rows)
cycle = {checked.encode([rows[(i+j) % period] for j in range(5)]) for i in range(period)}
assert period == len(cycle) == 42

def baseline(s):
    credit = 1
    for row in reversed(checked.decode(s)):
        if row.bit_count() != 2:
            break
        credit += 1
    return credit

assert all(baseline(s) <= v <= 11 for s, v in potential.items())

@cache
def outside_length(s):
    # A cycle disjoint from the witness would make this recursion fail.
    return 0 if s in cycle else 1 + max(map(outside_length, tight[s]), default=0)

@cache
def reaches_cycle(s):
    return s in cycle or any(map(reaches_cycle, tight[s]))

@cache
def entry_length(s):
    if s in cycle:
        return 0
    return 1 + max(entry_length(t) for t in tight[s] if reaches_cycle(t))

assert max(map(outside_length, tight)) == 29
assert max(entry_length(s) for s in tight if reaches_cycle(s)) == 4
for s in cycle:
    assert sum(t in cycle for t in tight[s]) == 1
    assert all(not reaches_cycle(t) for t in tight[s] if t not in cycle)
assert max(outside_length(t) for s in cycle for t in tight[s] if t not in cycle) == 4

# Test the twelve-column board, including all starts near the seam.
longest = 0
for shift in range(period):
    pair = [r | (rows[(i+shift) % period] << 6) for i, r in enumerate(rows)]
    feasible = []
    for y in range(period):
        feasible.append(all(
            sum((pair[(y+j*dy) % period] >> (x+j*dx)) & 1 for j in range(6)) >= 2
            for dx, dy in ((1,0), (1,1), (-1,1))
            for x in range(12) if 0 <= x+5*dx < 12
        ))
    for start in range(period):
        length = 0
        while length < period and feasible[(start+length) % period]:
            length += 1
        longest = max(longest, length)
assert longest == 4
print("Maximum tight-state counts outside, before and after the 42-cycle: 29, 4, 4.")
print("Maximum consecutive valid seam starts: 4.")
print("Every 35 transitions incur at least one slack unit across the two strips.")
