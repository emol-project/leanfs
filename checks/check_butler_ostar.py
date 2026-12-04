# The 6-Gamma of O* in LeanFS (tables/ostar_mult.json, the gauge of tools/gen_mult_cg.py) against Butler (1981),
# "Point Group Symmetry Applications", pp. 439-442, "O and T_d 6j Symbols", transcribed below. Standard library only.
#
# The two tables are in different gauges (Butler's own phases and multiplicity separations), so the comparison is
# between gauge invariants: for every 6j symbol {l1 l2 l3; l4 l5 l6} the sum of the squares over its multiplicity
# indices,
#     sum_(rstu) {l1 l2 l3; l4 l5 l6}_(rstu)^2  =  ||F_(e f)||^2 / (dim e dim f),
# where F is the LeanFS recoupling matrix of (a b) c -> d against a (b c) -> d with a, b, c, d = l1, l2, l4, l5 and
# e = l3, f = l6 (Edmonds' {j1 j2 j12; j3 j j23}). The block norm ||F_(e f)||^2 is invariant under orthogonal changes
# of the multiplicity labels and under sign changes (`tree_gauge`; check_nine_mult.py, item 4), and the sum of
# squares of a 6j over its four multiplicity indices is invariant in the same way. The symmetries of the 6j (column
# permutations, upper/lower exchange in two columns) keep the sum of squares, so every symbol is compared in the
# form Butler tabulates.
# Checks of the transcription itself: the four triads of every entry are allowed couplings of O*, and each symbol has
# exactly prod(multiplicities of its four triads) entries once the entries Butler omits by symmetry are restored;
# every symbol of O* with allowed triads appears.
# Erratum: under {1/2~ 2 3/2} Butler (p. 441) prints "3/2 2 1/2 0000+ -1/4"; the triad 1/2~ 2 1/2 is not allowed and
# the class {1/2~ 2 3/2; 3/2 2 3/2} would be missing, so it is read as 3/2 2 3/2 (LeanFS gives 1/16 there).
# Butler's labels: 0 = A1, 0~ = A2, 1 = T1, 1~ = T2, 2 = E, 1/2 = E1 (Gamma6), 1/2~ = E2 (Gamma7), 3/2 = U (Gamma8);
# here h = 1/2, h~ = 1/2~, q = 3/2. Values: '+1/2.3r2' = +1/(2*3*sqrt 2), '-1/r2.3' = -1/sqrt(2*3), dots are products.
# Usage: python3 check_butler_ostar.py
import itertools
import json
import math
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


LAB = {'0': 'a1', '0~': 'a2', '1': 't1', '1~': 't2', '2': 'e', 'h': 'e1', 'h~': 'e2', 'q': 'u'}

# header line "# l1 l2 l3", entry lines "l4 l5 l6 rstu sign value" (the interchange sign is kept, unused)
BUTLER = """
# 0 0 0
0 0 0 0000+ +1
# h h 0
0 0 h 0000+ -1/r2
h h 0 0000+ -1/2
# 1 h h
0 h h 0000+ +1/2
1 h h 0000+ +1/2.3
# 1 1 0
0 0 1 0000+ +1/r3
h h h 0000+ +1/r2.3
1 1 0 0000+ +1/3
# 1 1 1
h h h 0000+ +1/3
1 1 0 0000+ -1/3
1 1 1 0000+ +1/2.3
# q 1 h
0 h 1 0000+ -1/r2.3
h 1 h 0000+ -1/3
1 h 1 0000+ +1/2.3
q 1 h 0000+ -1/4.3
# q q 0
0 0 q 0000+ -1/2
h h 1 0000+ -1/2r2
1 1 h 0000+ -1/2r3
1 1 q 0000+ +1/2r3
1 1 q 1000+ 0
1 1 q 1100+ +1/2r3
q q 0 0000+ -1/4
# q q 1
h h 1 0000+ +1/2.3r2
h h 1 0001+ +1/3r2
1 0 q 0000+ +1/2r3
1 0 q 0001+ 0
1 0 q 0100+ 0
1 0 q 0101+ +1/2r3
1 1 h 0000+ -1/2.3r2
1 1 h 0001+ -1/3r2
1 1 q 0000+ -1/3r2
1 1 q 0001+ 0
1 1 q 1000+ 0
1 1 q 1001+ +1/2.3r2
1 1 q 1100+ +1/2.3r2
1 1 q 1101+ 0
q h 1 0000+ -1/2.3
q h 1 0001+ +1/2.3
q h 1 0100+ +1/2.3
q h 1 0101+ +1/4.3
q q 0 0000+ +1/4
q q 0 0001+ 0
q q 0 0010+ 0
q q 0 0011+ +1/4
q q 1 0000+ +1/4.3
q q 1 0001+ 0
q q 1 0010+ 0
q q 1 0011+ +1/4.3
q q 1 1000+ 0
q q 1 1001+ -1/2.3
q q 1 1010+ -1/2.3
q q 1 1011+ 0
q q 1 1100+ +1/4.3
q q 1 1101+ 0
q q 1 1110+ 0
q q 1 1111+ -1/2.3
# 2 1 1
0 1 1 0000+ +1/3
1 1 1 0000+ +1/2.3
2 1 1 0000+ +1/3
# 2 q h
0 h q 0000+ +1/2r2
h 1 1 0000+ +1/2r3
1 h q 0000+ +1/2r2
1 h q 0100+ 0
1 q h 0000+ +1/4
1 q q 0000+ 0
1 q q 0100+ +1/4
q 1 1 0000+ -1/2r2.3
q 1 1 0100+ +1/2r2.3
2 q h 0000+ -1/4
# 2 q q
0 q q 0000+ -1/4
h 1 1 0000+ +1/2r2.3
1 q h 0000+ 0
1 q h 0010+ +1/4
1 q q 0000+ +1/4
1 q q 0100+ 0
1 q q 0110+ 0
q 1 1 0000+ 0
q 1 1 0100+ +1/2r2.3
q 1 1 0110+ 0
2 q h 0000+ -1/4
2 q q 0000+ 0
# 2 2 0
0 0 2 0000+ +1/r2
h h q 0000+ +1/2
1 1 1 0000+ +1/r2.3
q q h 0000+ +1/2r2
q q q 0000+ -1/2r2
2 2 0 0000+ +1/2
# 2 2 2
1 1 1 0000+ -1/2r3
q q h 0000+ +1/2r2
q q q 0000+ 0
2 2 0 0000+ +1/2
2 2 2 0000+ 0
# 1~ 1 1
0 1 1 0000+ +1/3
1 1 1 0000+ +1/2.3
2 1 1 0000+ -1/2.3
1~ 1 1 0000+ +1/2.3
# 1~ q h
0 h q 0000+ +1/2r2
h 1 1 0000+ +1/2r3
1 h q 0000+ -1/2.3r2
1 h q 0100+ +1/3r2
1 q h 0000+ +1/4
1 q q 0000+ +1/2.3
1 q q 0100+ +1/2.3
1 q q 1000- -1/2.3
1 q q 1100- +1/4.3
q 1 1 0000+ +1/2r2.3
q 1 1 0100+ 0
2 q h 0000+ +1/4
2 q q 0000+ 0
2 q q 1000- +1/4
1~ q h 0000+ -1/4.3
# 1~ q q
0 q q 0000+ -1/4
0 q q 0001- 0
0 q q 1000+ 0
0 q q 1001+ +1/4
h 1 1 0000+ +1/2r2.3
h 1 1 0001- 0
1 q h 0000+ +1/2.3
1 q h 0001+ -1/2.3
1 q h 0010+ +1/2.3
1 q h 0011- +1/4.3
1 q q 0000+ -1/4.3
1 q q 0001- 0
1 q q 0100+ 0
1 q q 0101- +1/2.3
1 q q 0110+ +1/4.3
1 q q 0111- 0
1 q q 1000- 0
1 q q 1001+ +1/4.3
1 q q 1100- -1/2.3
1 q q 1101+ 0
1 q q 1110- 0
1 q q 1111+ +1/2.3
q 1 1 0000+ 0
q 1 1 0001- 0
q 1 1 0100+ 0
q 1 1 0101- +1/2r2.3
q 1 1 0110+ +1/2r2.3
q 1 1 0111- 0
2 q h 0000+ 0
2 q h 0001- +1/4
2 q q 0000+ +1/4
2 q q 0001- 0
2 q q 1000- 0
2 q q 1001+ 0
1~ q h 0000+ -1/2.3
1~ q h 0001- -1/2.3
1~ q h 0010- -1/2.3
1~ q h 0011+ +1/4.3
1~ q q 0000+ +1/4.3
1~ q q 0001- 0
1~ q q 0100- 0
1~ q q 0101+ -1/2.3
1~ q q 0110+ +1/4.3
1~ q q 0111- 0
1~ q q 1000- 0
1~ q q 1001+ +1/4.3
1~ q q 1100+ -1/2.3
1~ q q 1101- 0
1~ q q 1110- 0
1~ q q 1111+ -1/2.3
# 1~ 2 1
0 1 2 0000+ -1/r2.3
h h q 0000+ +1/2r3
h q q 0000+ -1/2r2.3
h q q 1000- +1/2r2.3
1 1 1 0000+ -1/2r3
1 2 1 0000+ 0
q h q 0000+ -1/2r2.3
q q h 0000+ +1/2r2.3
q q h 0010+ +1/2r2.3
q q q 0000+ 0
q q q 0010+ -1/2r2.3
q q q 1000- -1/2r2.3
q q q 1010- 0
2 1 2 0000+ -1/2r3
1~ 1 1 0000+ -1/2.3
1~ 2 1 0000+ +1/3
# 1~ 1~ 0
0 0 1~ 0000+ +1/r3
h h q 0000+ +1/r2.3
1 1 1 0000+ +1/3
1 1 2 0000+ -1/3
1 1 1~ 0000+ -1/3
q q h 0000+ +1/2r3
q q q 0000+ -1/2r3
q q q 1000- 0
q q q 1100+ +1/2r3
2 2 1 0000+ -1/r2.3
2 2 1~ 0000+ +1/r2.3
1~ 1~ 0 0000+ +1/3
# 1~ 1~ 1
h h q 0000+ +1/2.3
1 0 1~ 0000+ -1/3
1 1 1 0000+ -1/2.3
1 1 2 0000+ +1/2.3
1 1 1~ 0000+ -1/2.3
q h q 0000+ -1/2.3r2
q h q 0100- +1/3r2
q q h 0000+ -1/2.3r2
q q h 0010+ +1/3r2
q q q 0000+ -1/3r2
q q q 0010+ 0
q q q 1000- 0
q q q 1010- +1/2.3r2
q q q 1100+ -1/2.3r2
q q q 1110+ 0
2 1 1 0000+ -1/2r3
2 1 1~ 0000+ +1/2.3
1~ 1 1 0000+ +1/2.3
1~ 1 2 0000+ -1/2r3
1~ 1 1~ 0000+ -1/2.3
1~ 2 1 0000+ +1/2.3
1~ 2 1~ 0000+ -1/2r3
1~ 1~ 0 0000+ -1/3
1~ 1~ 1 0000+ +1/2.3
# 1~ 1~ 2
1 1 1 0000+ -1/2.3
1 1 2 0000+ -1/3
1 1 1~ 0000+ +1/2.3
q h q 0000+ +1/2r2.3
q h q 0100- +1/2r2.3
q q h 0000+ +1/2r2.3
q q q 0000+ 0
q q q 1000- -1/2r2.3
q q q 1100+ 0
2 0 1~ 0000+ +1/r2.3
2 2 1 0000+ -1/2r3
2 2 1~ 0000+ -1/2r3
1~ 1 1 0000+ -1/2r3
1~ 1 2 0000+ 0
1~ 1 1~ 0000+ -1/2r3
1~ 1~ 0 0000+ +1/3
1~ 1~ 1 0000+ +1/2.3
1~ 1~ 2 0000+ +1/3
# 1~ 1~ 1~
1 1 1 0000+ -1/2.3
q q h 0000+ +1/2r2.3
q q h 0010- 0
q q q 0000+ 0
q q q 1000- 0
q q q 1100+ -1/2r2.3
q q q 1110- 0
2 1 1 0000+ -1/2.3
1~ 1 1 0000+ -1/2.3
1~ 2 1 0000+ -1/2r3
1~ 1~ 0 0000+ +1/3
1~ 1~ 1 0000+ +1/2.3
1~ 1~ 2 0000+ -1/2.3
1~ 1~ 1~ 0000+ +1/2.3
# h~ q 1
0 1 q 0000+ -1/2r3
h q 1 0000+ -1/4
1 1 q 0000+ -1/2.3r2
1 1 q 0100+ +1/3r2
q q 1 0000+ -1/2.3
q q 1 0010+ -1/2.3
q q 1 0100+ -1/2.3
q q 1 0110+ +1/4.3
2 1 q 0000+ -1/2r2.3
1~ 1 q 0000+ +1/2r2.3
1~ 1 q 0100- 0
h~ q 1 0000+ -1/4.3
# h~ 2 q
0 q 2 0000+ +1/2r2
h 1 q 0000+ +1/4
h 2 q 0000+ +1/4
1 q 1 0000+ +1/2r2.3
1 q 1 0010+ +1/2r2.3
q 1 q 0000+ 0
q 1 q 0010+ -1/4
q 2 q 0000+ -1/4
2 q 2 0000+ -1/2r2
1~ q 1 0000+ +1/2r2.3
1~ q 1 0010- +1/2r2.3
h~ 1 q 0000+ +1/4
h~ 2 q 0000+ -1/4
# h~ 1~ h
0 h 1~ 0000+ -1/r2.3
h 1 q 0000+ +1/3
1 h 1~ 0000+ +1/3
1 q 1 0000+ +1/2r3
1 q 2 0000+ +1/2r3
1 q 1~ 0000+ +1/2.3
q 1 q 0000+ -1/2.3r2
q 1 q 0100- +1/3r2
q 2 q 0000+ +1/2r2
q 2 q 0100- 0
q 1~ h 0000+ -1/3
q 1~ q 0000+ +1/2.3r2
q 1~ q 0100- +1/3r2
2 q 1 0000+ -1/2r3
2 q 1~ 0000+ -1/2r3
1~ q 1 0000+ +1/2.3
1~ q 2 0000+ +1/2r3
1~ q 1~ 0000+ +1/2r3
h~ 1~ h 0000+ +1/2.3
# h~ 1~ q
0 q 1~ 0000+ +1/2r3
h 1 q 0000+ +1/4.3
h 2 q 0000+ +1/4
h 1~ q 0000+ -1/4
1 h 1~ 0000+ +1/2.3
1 q 1 0000+ +1/2r2.3
1 q 1 0010+ 0
1 q 2 0000+ -1/2r2.3
1 q 2 0010+ +1/2r2.3
1 q 1~ 0000+ -1/2.3r2
1 q 1~ 0010+ -1/3r2
q 1 q 0000+ +1/2.3
q 1 q 0010+ -1/2.3
q 1 q 0100- +1/2.3
q 1 q 0110- +1/4.3
q 2 q 0000+ 0
q 2 q 0100- -1/4
q 1~ h 0000+ +1/2.3r2
q 1~ h 0010- +1/3r2
q 1~ q 0000+ -1/2.3
q 1~ q 0010- +1/2.3
q 1~ q 0100- +1/2.3
q 1~ q 0110+ +1/4.3
2 h 1~ 0000+ -1/2r3
2 q 1 0000+ +1/2r2.3
2 q 1~ 0000+ -1/2r2.3
1~ h 1~ 0000+ +1/2r3
1~ q 1 0000+ -1/2.3r2
1~ q 1 0010- +1/3r2
1~ q 2 0000+ -1/2r2.3
1~ q 2 0010- -1/2r2.3
1~ q 1~ 0000+ +1/2r2.3
1~ q 1~ 0010- 0
h~ 1 q 0000+ +1/4
h~ 2 q 0000+ +1/4
h~ 1~ h 0000+ -1/3
h~ 1~ q 0000+ -1/4.3
# h~ h~ 0
0 0 h~ 0000+ -1/r2
h h 1~ 0000+ -1/2
1 1 q 0000+ -1/r2.3
1 1 h~ 0000+ +1/r2.3
q q 1 0000+ -1/2r2
q q 2 0000+ +1/2r2
q q 1~ 0000+ +1/2r2
2 2 q 0000+ +1/2
1~ 1~ h 0000+ -1/r2.3
1~ 1~ q 0000+ +1/r2.3
h~ h~ 0 0000+ -1/2
# h~ h~ 1
h h 1~ 0000+ +1/2.3
1 0 h~ 0000+ +1/r2.3
1 1 q 0000+ -1/2.3
1 1 h~ 0000+ -1/3
q h 1~ 0000+ -1/3
q q 1 0000+ -1/2.3r2
q q 1 0010+ +1/3r2
q q 2 0000+ -1/2r2
q q 2 0010+ 0
q q 1~ 0000+ +1/2.3r2
q q 1~ 0010+ +1/3r2
2 1 q 0000+ +1/2r3
1~ 1 q 0000+ -1/2r3
1~ 2 q 0000+ +1/2r3
1~ 1~ h 0000+ -1/3
1~ 1~ q 0000+ -1/2.3
h~ q 1 0000+ -1/3
h~ h~ 0 0000+ +1/2
h~ h~ 1 0000+ +1/2.3
# 0~ q q
0 q q 0000+ +1/4
1 q q 0000+ -1/4
1 q q 0100+ 0
1 q q 0110+ +1/4
2 q q 0000+ -1/4
1~ q q 0000+ +1/4
1~ q q 0100- 0
1~ q q 0110+ +1/4
0~ q q 0000+ -1/4
# 0~ 2 2
0 2 2 0000+ -1/2
h q q 0000+ +1/2r2
q q q 0000+ +1/2r2
2 2 2 0000+ +1/2
h~ q q 0000+ +1/2r2
0~ 2 2 0000+ +1/2
# 0~ 1~ 1
0 1 1~ 0000+ +1/3
h q q 0000+ -1/2r3
1 1 1~ 0000+ +1/3
1 2 2 0000+ +1/r2.3
1 1~ 1 0000+ +1/3
q q q 0000+ +1/2r3
q q q 0010+ 0
q q q 0100- 0
q q q 0110- -1/2r3
2 1 1~ 0000+ +1/3
2 1~ 1 0000+ +1/3
1~ 1 1~ 0000+ -1/3
1~ 2 2 0000+ -1/r2.3
1~ 1~ 1 0000+ -1/3
h~ q q 0000+ -1/2r3
0~ 1~ 1 0000+ +1/3
# 0~ h~ h
0 h h~ 0000+ +1/2
h 1 1~ 0000+ +1/r2.3
1 h h~ 0000+ +1/2
1 q q 0000+ +1/2r2
q 1 1~ 0000+ -1/r2.3
q 2 2 0000+ +1/2
q 1~ 1 0000+ -1/r2.3
2 q q 0000+ +1/2r2
1~ q q 0000+ -1/2r2
1~ h~ h 0000+ +1/2
h~ 1~ 1 0000+ -1/r2.3
0~ h~ h 0000+ -1/2
# 0~ 0~ 0
0 0 0~ 0000+ +1
h h h~ 0000+ +1/r2
1 1 1~ 0000+ +1/r3
q q q 0000+ +1/2
2 2 2 0000+ -1/r2
1~ 1~ 1 0000+ +1/r3
h~ h~ h 0000+ +1/r2
0~ 0~ 0 0000+ +1
"""


def value_sq(s):
    """The square of a value '+1/2.3r2' as a Fraction."""
    if s in ('0', '+0', '-0'):
        return Fraction(0)
    s = s.lstrip('+-')
    num, _, den = s.partition('/')
    assert num == '1', s
    if not den:
        return Fraction(1)
    a, _, b = den.partition('r')
    A = math.prod(int(x) for x in a.split('.')) if a else 1
    B = math.prod(int(x) for x in b.split('.')) if b else 1
    return Fraction(1, A * A * B)


def parse():
    sym, cur = {}, None
    for line in BUTLER.strip().splitlines():
        t = line.split()
        if t[0] == '#':
            cur = tuple(LAB[x] for x in t[1:4])
            continue
        low = tuple(LAB[x] for x in t[0:3])
        mult = t[3].rstrip('+-')
        val = t[-1]
        key = cur + low
        sym.setdefault(key, []).append((mult, value_sq(val)))
    return {s: sorted(complete(s, e).items()) for s, e in sym.items()}


with open(os.path.join(ROOT, 'tables', 'ostar_mult.json')) as fh:
    T = json.load(fh)
CH, DIM = T['channels'], T['dim']
MULT = {tuple(k.split('|')): len(v) for k, v in T['cg'].items()}


def mult(x, y, z):
    return MULT.get((x, y, z), 0)


def triads(s):
    l1, l2, l3, l4, l5, l6 = s
    return [(l1, l2, l3), (l1, l5, l6), (l4, l2, l6), (l4, l5, l3)]


def allowed(s):
    return all(mult(*t) > 0 for t in triads(s))


def index_maps():
    """The 24 symmetries of a 6j as index maps p: the image of s is (s[p[0]], ..., s[p[5]])."""
    out = []
    for perm in itertools.permutations(range(3)):
        for flip in ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
            up = [perm[k] + 3 * flip[k] for k in range(3)]
            lo = [perm[k] + 3 * (1 - flip[k]) for k in range(3)]
            out.append(up + lo)
    return out


MAPS = index_maps()
# Butler's multiplicity digits rstu belong to the triads (l1 l5 l6), (l4 l2 l6), (l4 l5 l3), (l1 l2 l3), in this order
# (read off the tables: in {3/2 3/2 0; 1 1 3/2} the two-fold triads 3/2 x 1 -> 3/2 carry the first two digits)
BTRI = [frozenset(x) for x in ((0, 4, 5), (3, 1, 5), (3, 4, 2), (0, 1, 2))]


def images(s):
    return [tuple(s[i] for i in p) for p in MAPS]


def complete(s, ent):
    """Butler lists one entry of each orbit of the stabilizer of s (a symmetry of the symbol that permutes its
    triads permutes the digits, with a sign); restore the omitted entries, keeping the squares."""
    full = dict(ent)
    for p in MAPS:
        if tuple(s[i] for i in p) != s:
            continue
        # triad i of the image is triad sigma(i) of s
        sigma = [BTRI.index(frozenset(p[k] for k in T)) for T in BTRI]
        for m, v in list(ent):
            full.setdefault(''.join(m[sigma[i]] for i in range(4)), v)
    return full


def canon(s):
    return min(images(s))


# LeanFS: the block norms, keyed by the 6j labels
SIX = {}
for ent in T['six']:
    a, b, c, d = ent['abcd']
    F = ent['F']
    for i, (e, _, _) in enumerate(ent['left']):
        for j, (f, _, _) in enumerate(ent['right']):
            key = (a, b, e, c, d, f)
            SIX[key] = SIX.get(key, 0.0) + F[i][j] ** 2


def lean_sq(s):
    return SIX.get(s, 0.0) / (DIM[s[2]] * DIM[s[5]])


B = parse()
bad_tri = [s for s in B if not allowed(s)]
report("every transcribed entry has four allowed triads of O*", not bad_tri, f"{len(B)} symbols, "
       f"{sum(len(v) for v in B.values())} entries" + (f"; bad {bad_tri[:3]}" if bad_tri else ""))
bad_cnt = [s for s in B if len(B[s]) != math.prod(mult(*t) for t in triads(s)) or
           len({m for m, _ in B[s]}) != len(B[s])]
report("each symbol has prod(multiplicities) entries, after the stabilizer orbits", not bad_cnt,
       "" if not bad_cnt else f"bad {[(s, len(B[s])) for s in bad_cnt[:3]]}")
# the symmetries keep the sum of squares (LeanFS side), and every allowed symbol of O* is in Butler's list
classes = {}
for s in itertools.product(CH, repeat=6):
    if allowed(s):
        classes.setdefault(canon(s), []).append(s)
sym_ok = all(max(abs(lean_sq(s) - lean_sq(v[0])) for s in v) < 1e-9 for v in classes.values())
report("LeanFS: the sum of squares is the same on each symmetry class of 6j symbols", sym_ok, f"{len(classes)} classes")
bk = {canon(s) for s in B}
missing = [c for c in classes if c not in bk]
report("every symmetry class of O* with allowed triads is tabulated by Butler", not missing,
       f"{len(classes)} classes, {len(bk)} in Butler" + (f"; missing {missing[:4]}" if missing else ""))
dup = {}
for s in B:
    dup.setdefault(canon(s), []).append(s)
dup = {c: v for c, v in dup.items() if len(v) > 1}
report("symbols Butler lists in two forms have the same sum of squares",
       all(len({sum(x for _, x in B[s]) for s in v}) == 1 for v in dup.values()),
       f"{len(dup)} classes, e.g. {next(iter(dup.values()))}")
mism = []
for s, ent in B.items():
    bs = float(sum(v for _, v in ent))
    ls = lean_sq(s)
    if abs(bs - ls) > 1e-9:
        mism.append((s, bs, ls))
for s, bs, ls in mism[:10]:
    print(f"    mismatch {s}: Butler {bs:.6f}, LeanFS {ls:.6f}")
report("sum over multiplicity of {6j}^2: Butler = LeanFS for every tabulated symbol", not mism,
       f"{len(B)} symbols, {len(mism)} mismatches")
# per entry, for the multiplicity-free symbols: |6j| agrees (signs depend on the gauge)
free = [s for s in B if len(B[s]) == 1]
report("multiplicity-free symbols: |6j| agrees", all(abs(float(B[s][0][1]) - lean_sq(s)) < 1e-9 for s in free),
       f"{len(free)} symbols")
# control: exchanging two values between symbols of different size is detected
s1 = next(s for s in free if B[s][0][1] == Fraction(1, 36))
s2 = next(s for s in free if B[s][0][1] == Fraction(1, 9))
report("control: a value moved to another symbol is detected",
       abs(float(B[s2][0][1]) - lean_sq(s1)) > 1e-6)
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
