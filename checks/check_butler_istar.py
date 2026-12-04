# The 6-Gamma of I* in LeanFS (tables/istar_mult.json, the gauge of tools/gen_mult_cg.py) against Butler (1981),
# "Point Group Symmetry Applications", pp. 444-461, "K 6j Symbols" (K = the icosahedral group), transcribed in
# checks/butler_k6j.txt. Standard library only. The method is that of check_butler_ostar.py: gauge invariants,
#     sum_(rstu) {l1 l2 l3; l4 l5 l6}_(rstu)^2  =  ||F_(e f)||^2 / (dim e dim f),
# a, b, c, d = l1, l2, l4, l5, e = l3, f = l6; Butler's omitted entries (stabilizer orbits of a symbol) are restored.
# The LeanFS table has the 6-Gamma for spinorial a, b, c (216 blocks): the symbols with four spinorial labels (two
# columns) are compared, in the form that puts the spinors at l1, l2, l4, l5. A symbol with a spinor has three or four
# (each triad has 0 or 2); for those with three, and for those with integer labels only, the 6-Gamma is computed here
# from the stored couplings of tables/istar_mult.json (the same gauge) with six of tools/gen_mult_cg.py.
# Butler's labels (SO(3) branching): 0 = A, 1/2 = E1', 1 = T1, 3/2 = G', 2 = H, 5/2 = I', 3 = G, 1~ = T2, 1/2~ = E2';
# here h = 1/2, q = 3/2, f = 5/2, h~ = 1/2~. Values: '+r5/2.3r2' = +sqrt 5/(2*3*sqrt 2), '-11/4.3.5', dots are products.
# Usage: python3 check_butler_istar.py
import itertools
import json
import math
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


LAB = {'0': 'a', 'h': 'e1', '1': 't1', 'q': "g'", '2': 'h', 'f': "i'", '3': 'g', '1~': 't2', 'h~': 'e2'}
SPIN = {'e1', "g'", "i'", 'e2'}
PART = re.compile(r'^(\d+(?:\.\d+)*)?(?:r(\d+(?:\.\d+)*))?$')


def part_sq(s):
    """(integer group)(r group) -> its square, a Fraction."""
    m = PART.match(s)
    assert m and s, s
    a = math.prod(int(x) for x in m.group(1).split('.')) if m.group(1) else 1
    b = math.prod(int(x) for x in m.group(2).split('.')) if m.group(2) else 1
    return Fraction(a * a * b)


def value_sq(s):
    s = s.lstrip('+-')
    if s == '0':
        return Fraction(0)
    num, _, den = s.partition('/')
    return part_sq(num) / (part_sq(den) if den else 1)


def parse(path):
    sym, cur = {}, None
    with open(path, encoding='utf-8') as fh:
        for n, line in enumerate(fh, 1):
            t = line.split()
            if not t or t[0].startswith('%'):
                continue
            if t[0] == '#':
                cur = tuple(LAB[x] for x in t[1:4])
                continue
            assert len(t) == 5 and re.match(r'^[012]{4}[+-]$', t[3]), (n, line)
            key = cur + tuple(LAB[x] for x in t[0:3])
            sym.setdefault(key, []).append((t[3][:4], value_sq(t[4]), n))
    return sym


with open(os.path.join(ROOT, 'tables', 'istar_mult.json')) as fh:
    T = json.load(fh)
CH, DIM = T['channels'], T['dim']
MULT = {tuple(k.split('|')): len(v) for k, v in T['cg'].items()}


def mult(x, y, z):
    return MULT.get((x, y, z), 0)


def triads(s):
    return [(s[0], s[1], s[2]), (s[0], s[4], s[5]), (s[3], s[1], s[5]), (s[3], s[4], s[2])]


def allowed(s):
    return all(mult(*t) > 0 for t in triads(s))


MAPS = []
for perm in itertools.permutations(range(3)):
    for flip in ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
        MAPS.append([perm[k] + 3 * flip[k] for k in range(3)] + [perm[k] + 3 * (1 - flip[k]) for k in range(3)])
BTRI = [frozenset(x) for x in ((0, 4, 5), (3, 1, 5), (3, 4, 2), (0, 1, 2))]


def images(s):
    return [tuple(s[i] for i in p) for p in MAPS]


def canon(s):
    return min(images(s))


def complete(s, ent):
    full = {m: v for m, v, _ in ent}
    for p in MAPS:
        if tuple(s[i] for i in p) != s:
            continue
        sigma = [BTRI.index(frozenset(p[k] for k in T_)) for T_ in BTRI]
        for m, v, _ in ent:
            full.setdefault(''.join(m[sigma[i]] for i in range(4)), v)
    return full


SIX = {}
for ent in T['six']:
    a, b, c, d = ent['abcd']
    for i, (e, _, _) in enumerate(ent['left']):
        for j, (f, _, _) in enumerate(ent['right']):
            key = (a, b, e, c, d, f)
            SIX[key] = SIX.get(key, 0.0) + ent['F'][i][j] ** 2


def lean_form(s):
    """A form of the symbol in the LeanFS table (spinors at l1, l2, l4, l5), or None."""
    for x in images(s):
        if x[0] in SPIN and x[1] in SPIN and x[3] in SPIN:
            return x
    return None


def lean_sq(x):
    return SIX.get(x, 0.0) / (DIM[x[2]] * DIM[x[5]])


# the symbols with three spinors: the 6-Gamma from the stored couplings (same gauge), with `six` of gen_mult_cg
sys.path.insert(0, os.path.join(ROOT, 'tools'))
from gen_mult_cg import adj, six  # noqa: E402


class _G:
    CH, DIM = CH, DIM


CG = {tuple(k.split('|')): [[[complex(*v) for v in row] for row in B] for B in Bs] for k, Bs in T['cg'].items()}
AG = adj(CG)
_F = {}


def comp_sq(s):
    """sum of squares of the symbol s, from F(l1 l2 l4 -> l5) computed from the couplings."""
    a, b, e, c, d, f = s
    if (a, b, c, d) not in _F:
        left, right, F = six(_G, CG, AG, a, b, c, d)
        acc = {}
        for i, (ee, _, _) in enumerate(left):
            for j, (ff, _, _) in enumerate(right):
                acc[(ee, ff)] = acc.get((ee, ff), 0.0) + abs(F[i][j]) ** 2
        _F[(a, b, c, d)] = acc
    return _F[(a, b, c, d)].get((e, f), 0.0) / (DIM[e] * DIM[f])


RAW = parse(os.path.join(HERE, 'butler_k6j.txt'))
B = {s: complete(s, e) for s, e in RAW.items()}
bad_tri = [(s, RAW[s][0][2]) for s in B if not allowed(s)]
report("every transcribed entry has four allowed triads of I*", not bad_tri,
       f"{len(B)} symbols, {sum(len(v) for v in RAW.values())} lines" + (f"; bad (symbol, line) {bad_tri[:4]}" if bad_tri else ""))
bad_cnt = [(s, len(B[s]), math.prod(mult(*t) for t in triads(s)), RAW[s][0][2]) for s in B
           if allowed(s) and len(B[s]) != math.prod(mult(*t) for t in triads(s))]
report("each symbol has prod(multiplicities) entries, after the stabilizer orbits", not bad_cnt,
       "" if not bad_cnt else f"bad (symbol, have, want, line) {bad_cnt[:4]}")
classes = {}
for s in itertools.product(CH, repeat=6):
    if allowed(s):
        classes.setdefault(canon(s), []).append(s)
spin_cls = {c for c in classes if any(x in SPIN for x in c)}
cmp_cls = {c for c in spin_cls if lean_form(c) is not None}
report("the classes with four spinorial labels all have a form in the LeanFS table (those with three do not)",
       all(lean_form(c) in SIX for c in cmp_cls) and all(sum(x in SPIN for x in c) == 4 for c in cmp_cls)
       and all(sum(x in SPIN for x in c) == 3 for c in spin_cls - cmp_cls),
       f"{len(cmp_cls)} classes compared, {len(spin_cls - cmp_cls)} with three spinors not in the table")
bk = {canon(s) for s in B}
missing = sorted(c for c in classes if c not in bk)
report("every symmetry class of I* with allowed triads is tabulated by Butler", not missing,
       f"{len(classes)} classes, {len(bk & set(classes))} in Butler" + (f"; missing {missing[:4]}" if missing else ""))
dup = {}
for s in B:
    dup.setdefault(canon(s), []).append(s)
dup = {c: v for c, v in dup.items() if len(v) > 1}
bad_dup = [(v, [RAW[s][0][2] for s in v]) for v in dup.values() if len({sum(B[s].values()) for s in v}) > 1]
report("symbols Butler lists in two forms have the same sum of squares", not bad_dup,
       f"{len(dup)} classes" + (f"; bad (forms, lines) {bad_dup[:3]}" if bad_dup else ""))
mism, ncmp = [], 0
for s, ent in B.items():
    x = lean_form(s)
    if not allowed(s) or x is None:
        continue
    ncmp += 1
    bs, ls = float(sum(ent.values())), lean_sq(x)
    if abs(bs - ls) > 1e-9:
        mism.append((s, bs, ls, RAW[s][0][2]))
three = [s for s in B if allowed(s) and lean_form(s) is None]
for s in three:
    bs, ls = float(sum(B[s].values())), comp_sq(s)
    if abs(bs - ls) > 1e-9:
        mism.append((s, bs, ls, RAW[s][0][2]))
probe = sorted(SIX)[::37]
report("the 6-Gamma computed from the stored couplings reproduces the stored table (sample)",
       all(abs(comp_sq(x) - lean_sq(x)) < 1e-9 for x in probe), f"{len(probe)} symbols")
for s, bs, ls, n in mism[:20]:
    print(f"    mismatch {s} (line {n}): Butler {bs:.6f}, LeanFS {ls:.6f}")
report("sum over multiplicity of {6j}^2: Butler = LeanFS for every tabulated symbol", not mism,
       f"{ncmp} with four spinors (stored table), {len(three)} others (from the couplings), {len(mism)} mismatches")
free = [s for s in B if allowed(s) and list(B[s]) == ['0000'] and math.prod(mult(*x) for x in triads(s)) == 1]
vals = {}
for s in free:
    vals.setdefault(B[s]['0000'], s)
(v1, s1), (v2, s2) = sorted(vals.items())[-2:]
report("control: a value moved to another symbol is detected",
       abs(float(v2) - (lean_sq(lean_form(s1)) if lean_form(s1) else comp_sq(s1))) > 1e-6, f"{s2} -> {s1}")
SW = {'e1': 'e2', 'e2': 'e1', 't1': 't2', 't2': 't1'}
nsw = 0
for s, ent in B.items():
    y = tuple(SW.get(x, x) for x in s)
    if allowed(s) and allowed(y):
        x = lean_form(y)
        nsw += abs(float(sum(ent.values())) - (lean_sq(x) if x else comp_sq(y))) > 1e-9
# a limitation, not a control: the squares are rational, and the outer automorphism (sqrt 5 -> -sqrt 5, which swaps
# E1' <-> E2' and T1 <-> T2) keeps them, so this comparison does not tell which of 1/2, 1/2~ is the j = 1/2 channel
report("(limitation) the sums of squares are the same after 1/2 <-> 1/2~, 1 <-> 1~ (the outer automorphism)", nsw == 0,
       f"{nsw} mismatches")
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
