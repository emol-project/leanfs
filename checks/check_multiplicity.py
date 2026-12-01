# Multiplicity check: coulomb_two_shell_explicit and the scale lam (coulomb_two_shell_physical) for a shell in which
# the same J occurs twice, so that the labels r of the conventions (RE k J with two elements) are really used.
# (9/2)^3 contains J = 9/2 twice; the other checks stop at j = 5/2 or at 4 electrons of j <= 5/2, where every J of a
# shell occurs once. The computation is that of check_explicit.py (Slater determinants, Gram-Schmidt
# within each J, cfp read off the states), run for j1 = 9/2, j2 = 1/2 and j1 = 1/2, j2 = 9/2 with 3 electrons.
# Usage: python3 check_multiplicity.py check_explicit.py
import sys
from itertools import combinations
from collections import Counter
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_explicit.py')).read(); exec(src[:src.index("tot = bad")])

def shell_J(e, k):
    """The J (doubled) of j^k, j = e/2, with multiplicities, by counting M."""
    cnt = Counter(sum(c) for c in combinations(range(-e, e + 1, 2), k))
    out = {}
    for M in sorted((m for m in cnt if m >= 0), reverse=True):
        n = cnt[M] - cnt.get(M + 2, 0)
        if n: out[M] = n
    return out

mult = shell_J(9, 3)
assert mult[9] == 2 and all(v == 1 for J, v in mult.items() if J != 9), mult
print("(9/2)^3: J (doubled) with multiplicity", mult)

tot = bad = diff = 0
for e1, e2 in ((9, 1), (1, 9)):
    for trial in range(2):
        for (same, p, l) in run(e1, e2, 1, trial):
            tot += 1; diff += not same
            bad += abs(p - l) > 1e-9 * max(1, abs(p))
print(f"{tot} elements ({diff} changing the occupations), coulomb_two_shell_explicit bad: {bad}")
rs = run(9, 1, 1, 0, scaled=False)
d = [(p, l) for (same, p, l) in rs if not same and abs(p) > 1e-9]
nb = sum(1 for (p, l) in d if abs(p - l) > 1e-9 * max(1, abs(p)))
print(f"control: without the scale lam, occupation-changing elements bad: {nb} of {len(d)}")
assert bad == 0 and nb > 0
