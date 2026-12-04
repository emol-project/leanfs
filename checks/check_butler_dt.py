# The 6-Gamma of D_n* (n = 2..6) and T* against Butler (1981), "Point Group Symmetry Applications", pp. 432-438,
# "D_n and T 6j Symbols", transcribed in checks/butler_dt6j.txt. Standard library only.
# The couplings are those that check_dihedral.py (n even), check_dihedral_odd.py (n odd) and check_tetrahedral.py
# solve numerically for the Lean channels (`DicCh`, `DicOdd`, `TStar`); they are imported from those scripts (which
# run their own checks on import). Those couplings are in arbitrary, non-unitary gauges b : z -> x (x) y with duals a,
# so the gauge invariant is, for the 6j {a b e; c d f} (Edmonds' (a b) e, c -> d against a, (b c) f -> d),
#     sum_(rstu) {6j}^2 = sum_(r s r' s') F_(ers, fr's') G_(fr's', ers) / (dim e dim f),   G = F^-1,
# with F = tr(L_ers R_fr's') / dim d, G = tr(L'_fr's' R'_ers) / dim d, L = a_s (a_r (x) 1), R = (1 (x) b_r') b_s',
# L' = a_s' (1 (x) a_r'), R' = (b_r (x) 1) b_s. In a unitary gauge G = F^dagger and this is the block norm of
# check_butler_ostar.py; in any gauge it is invariant. Butler's labels (SO(3) branching, |m|): 0 = A1, 0~ = A2, the
# two-dimensional E_m of the Lean channels is m/2 (rotation eigenvalue exp(i pi m / n) = exp(2 pi i mu / n), mu =
# m/2), and B1, B2 are n/2 and n/2~ (n even) or n/2 and -n/2 (n odd); for T: 0 = A, 1/2 = E', 1 = T, 3/2 and -3/2 =
# F1, F2, 2 and -2 = 1E, 2E. Which of the two one-dimensional (or conjugate) channels gets which label is not fixed by
# the labels, so each assignment is tried and the one that matches is reported.
# Complex channels (D_n*, n odd; T*): Butler's triads carry conjugates (Derome-Sharp), so his {l1 l2 l3; l4 l5 l6} is a
# recoupling with some slots conjugated; every pattern of conjugated slots is tried (T: l3 -> e*, as derived from
# (l1 l2 l3)(l1* l5 l6*)(l4* l2* l6)(l4 l5* l3*)). The 6j symmetries also carry conjugations there, so the classes
# are the orbits of the slot maps (permutation and conjugation) found to keep every allowed symbol and its value,
# with the conjugation of all labels (Butler lists a symbol or its conjugate, p. 430).
# Usage: python3 check_butler_dt.py
import contextlib
import importlib
import io
import itertools
import math
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


def quiet_import(name):
    with contextlib.redirect_stdout(io.StringIO()):
        return importlib.import_module(name)


DE, DO, TE = quiet_import('check_dihedral'), quiet_import('check_dihedral_odd'), quiet_import('check_tetrahedral')


# ---------------------------------------------------------------- matrices
def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def eye(k):
    return [[1 if i == j else 0 for j in range(k)] for i in range(k)]


def trace(M):
    return sum(M[i][i] for i in range(len(M)))


# ---------------------------------------------------------------- the groups: channels, dims, couplings
class Grp:
    def __init__(self, name, chs, dim, cp):
        self.name, self.chs, self.dim = name, chs, dim
        self.cp = {}
        for x, y in itertools.product(chs, repeat=2):
            self.cp[(x, y)] = cp(x, y)

    def B(self, x, y, z):
        return self.cp[(x, y)].get(z, [])

    def mult(self, x, y, z):
        return len(self.B(x, y, z))

    def sq(self, s):
        """sum of squares of the 6j s = (a, b, e, c, d, f), from the invariant above."""
        a, b, e, c, d, f = s
        D = self.dim
        tot = 0
        for br, ar in self.B(a, b, e):
            for bs, as_ in self.B(e, c, d):
                L = mm(as_, kron(ar, eye(D(c))))
                Rp = mm(kron(br, eye(D(c))), bs)
                for bR, aR in self.B(b, c, f):
                    for bS, aS in self.B(a, f, d):
                        R = mm(kron(eye(D(a)), bR), bS)
                        Lp = mm(aS, kron(eye(D(a)), aR))
                        tot += trace(mm(L, R)) * trace(mm(Lp, Rp))
        return (tot / D(d) ** 2 / (D(e) * D(f))).real if isinstance(tot, complex) else tot / D(d) ** 2 / (D(e) * D(f))


def dihedral(n):
    M = DE if n % 2 == 0 else DO

    def cp(x, y):
        out, _ = M.couplings(n, x, y)
        return {z: [ba] for z, ba in (out or {}).items()}
    return Grp(f"D{n}", M.channels(n), M.dim, cp)


def tetra():
    def cp(x, y):
        return TE.couplings(x, y) or {}
    return Grp("T", TE.chs, TE.dim, cp)


HALF = {'h': 1, 'q': 3, 'f': 5}


def twice(tok):
    """2 |m| for a label token (without ~ and -)."""
    t = tok.lstrip('-').rstrip('~')
    return HALF[t] if t in HALF else 2 * int(t)


def label_maps(G):
    """The possible maps from Butler's tokens to the channels of G."""
    if G.name == 'T':
        base = {'0': 'A', 'h': "E'", '1': 'T'}
        out = []
        for f1, e1 in itertools.product(('F1', 'F2'), ('1E', '2E')):
            m = dict(base)
            m.update({'q': f1, '-q': 'F2' if f1 == 'F1' else 'F1', '2': e1, '-2': '2E' if e1 == '1E' else '1E'})
            out.append(('q, 2 -> ' + f1 + ', ' + e1, m))
        return out
    n = int(G.name[1:])
    tokn = {1: 'h', 3: 'q', 5: 'f'}.get(n, str(n // 2)) if n % 2 else str(n // 2)
    other = tokn + '~' if n % 2 == 0 else '-' + tokn
    base = {'0': ('A', 1), '0~': ('A', 2)}
    for m in range(1, n):
        base[{1: 'h', 3: 'q', 5: 'f'}.get(m, str(m // 2)) if m % 2 else str(m // 2)] = ('E', m)
    out = []
    for b1 in (1, 2):
        mp = dict(base)
        mp.update({tokn: ('B', b1), other: ('B', 3 - b1)})
        out.append((f"{tokn} -> B{b1}", mp))
    return out


# ---------------------------------------------------------------- Butler's tables
PART = re.compile(r'^(\d+(?:\.\d+)*)?(?:r(\d+(?:\.\d+)*))?$')


def part_sq(s):
    m = PART.match(s)
    assert m and s, s
    a = math.prod(int(x) for x in m.group(1).split('.')) if m.group(1) else 1
    b = math.prod(int(x) for x in m.group(2).split('.')) if m.group(2) else 1
    return Fraction(a * a * b)


def value_sq(s):
    """|value|^2; an imaginary unit i has modulus 1."""
    s = s.lstrip('+-')
    if s == '0':
        return Fraction(0)
    num, _, den = s.partition('/')
    num = num.replace('i', '') or '1'
    return part_sq(num) / (part_sq(den) if den else 1)


def parse(path):
    tabs, grp, cur = {}, None, None
    with open(path, encoding='utf-8') as fh:
        for n, line in enumerate(fh, 1):
            t = line.split()
            if not t or t[0].startswith('%'):
                continue
            if t[0] == '@':
                grp = t[1]
                tabs.setdefault(grp, {})
                continue
            if t[0] == '#':
                cur = tuple(t[1:4])
                continue
            assert len(t) == 5 and re.match(r'^[012]{4}[+-]$', t[3]), (n, line)
            tabs[grp].setdefault(cur + tuple(t[0:3]), []).append((t[3][:4], value_sq(t[4]), n))
    return tabs


MAPS = []
for perm in itertools.permutations(range(3)):
    for flip in ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
        MAPS.append([perm[k] + 3 * flip[k] for k in range(3)] + [perm[k] + 3 * (1 - flip[k]) for k in range(3)])
BTRI = [frozenset(x) for x in ((0, 4, 5), (3, 1, 5), (3, 4, 2), (0, 1, 2))]


def canon(s):
    return min(tuple(s[i] for i in p) for p in MAPS)


def complete(s, ent):
    full = {m: v for m, v, _ in ent}
    for p in MAPS:
        if tuple(s[i] for i in p) != s:
            continue
        sigma = [BTRI.index(frozenset(p[k] for k in T_)) for T_ in BTRI]
        for m, v, _ in ent:
            full.setdefault(''.join(m[sigma[i]] for i in range(4)), v)
    return full


def triads(s):
    return [(s[0], s[1], s[2]), (s[0], s[4], s[5]), (s[3], s[1], s[5]), (s[3], s[4], s[2])]


def our_triads(y):
    """the couplings of the recoupling y = (a, b, e, c, d, f): a b -> e, e c -> d, b c -> f, a f -> d (ordered)."""
    a, b, e, c, d, f = y
    return [(a, b, e), (e, c, d), (b, c, f), (a, f, d)]


def conj_map(G):
    """complex conjugation on the channels (F1 <-> F2, 1E <-> 2E for T*; B1 <-> B2 for D_n*, n odd)."""
    if G.name == 'T':
        c = {'F1': 'F2', 'F2': 'F1', '1E': '2E', '2E': '1E'}
    elif int(G.name[1:]) % 2:
        c = {('B', 1): ('B', 2), ('B', 2): ('B', 1)}
    else:
        c = {}
    return {x: c.get(x, x) for x in G.chs}


PATS = list(itertools.product((0, 1), repeat=6))


def image(s, mp, cj, pat):
    return tuple(cj[mp[x]] if p else mp[x] for x, p in zip(s, pat))


def entries_ok(G, raw, mp, cj, pat):
    """The bad entries (triads not allowed, or not prod(multiplicities) entries) under one label map and pattern."""
    bad = []
    for s, ent in raw.items():
        y = image(s, mp, cj, pat)
        want = math.prod(G.mult(*t) for t in our_triads(y))
        if want == 0 or len(complete(s, ent)) != want:
            bad.append((y, len(complete(s, ent)), want, ent[0][2]))
    return bad


def mismatches(G, raw, mp, cj, pat):
    out = []
    for s, ent in raw.items():
        y = image(s, mp, cj, pat)
        bs, ls = float(sum(complete(s, ent).values())), G.sq(y)
        if abs(bs - ls) > 1e-9:
            out.append((y, bs, ls, ent[0][2]))
    return out


def our_symmetries(G):
    """All allowed recoupling symbols y with their sums of squares, and the maps (a permutation of the six slots
    with a conjugation of some slots) that send every allowed symbol to an allowed one with the same value; for
    complex channels the 6j symmetries carry conjugations, so they are found here rather than assumed."""
    cj = conj_map(G)
    Y = [y for y in itertools.product(G.chs, repeat=6) if all(G.mult(*t) for t in our_triads(y))]
    val = {y: G.sq(y) for y in Y}
    syms = []
    pats = PATS if any(cj[x] != x for x in G.chs) else [(0,) * 6]
    for p in MAPS:
        for pat in pats:
            ok = True
            for y in Y:
                z = tuple(cj[y[i]] if c else y[i] for i, c in zip(p, pat))
                if z not in val or abs(val[z] - val[y]) > 1e-9:
                    ok = False
                    break
            if ok:
                syms.append((p, pat))
    return Y, val, syms


def missing_classes(G, raw, mp, cj, pat):
    """The classes (orbits of `our_symmetries`) of allowed symbols with no transcribed symbol."""
    Y, val, syms = our_symmetries(G)
    par = {y: y for y in Y}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for y in Y:
        for p, pt in syms:
            z = tuple(cj[y[i]] if c else y[i] for i, c in zip(p, pt))
            par[find(y)] = find(z)
    orbits = {find(y) for y in Y}
    hit = {find(image(s, mp, cj, pat)) for s in raw}
    return len(orbits), sorted(orbits - hit), len(syms)

TABS = parse(os.path.join(HERE, 'butler_dt6j.txt'))
GROUPS = [dihedral(n) for n in (2, 3, 4, 5, 6)] + [tetra()]
report("the transcription has the tables of D2, D3, D4, D5, D6, T", sorted(TABS) == sorted(G.name for G in GROUPS),
       f"{sorted(TABS)}")
for G in GROUPS:
    raw, cj = TABS.get(G.name, {}), conj_map(G)
    cand, best = [], None
    for lab, mp in label_maps(G):
        for pat in PATS:
            bad = entries_ok(G, raw, mp, cj, pat)
            if not bad:
                cand.append((lab, mp, pat))
            elif best is None or len(bad) < len(best[1]):
                best = ((lab, pat), bad)
    good = [(lab, mp, pat) for lab, mp, pat in cand if not mismatches(G, raw, mp, cj, pat)]
    if not cand:
        for y, have, want, line in best[1][:5]:
            print(f"    {G.name}: symbol {y} (line {line}) has {have} entries, the triads allow {want}")
        report(f"{G.name}: Butler = LeanFS", False, f"no label map and conjugation pattern fits the triads; best {best[0]}")
        continue
    if not good:
        lab, mp, pat = cand[0]
        for y, bs, ls, line in mismatches(G, raw, mp, cj, pat)[:8]:
            print(f"    {G.name}: mismatch {y} (line {line}): Butler {bs:.6f}, LeanFS {ls:.6f}")
        report(f"{G.name}: Butler = LeanFS", False, f"{len(cand)} fits of the triads, none of the values")
        continue
    lab, mp, pat = good[0]
    norb, miss, nsyms = missing_classes(G, raw, mp, cj, pat)
    for c in miss[:4]:
        print(f"    {G.name}: class {c} not in Butler")
    report(f"{G.name}: sum over multiplicity of {{6j}}^2, Butler = LeanFS couplings, all classes tabulated", not miss,
           f"{len(raw)} symbols, {norb} classes ({nsyms} symmetries); labels {lab}, conjugated slots {pat}; "
           f"{len(good)} of {len(cand)} triad fits match the values")
# control: two values of D4 exchanged are detected under every label assignment and pattern that fits the triads
G4 = GROUPS[2]
raw = dict(TABS.get('D4', {}))
vs = {}
for s in raw:
    vs.setdefault(raw[s][0][1], s)
if len(vs) >= 2:
    (v1, s1), (v2, s2) = sorted(vs.items())[-2:]
    raw[s1], raw[s2] = raw[s2], raw[s1]
    cj = conj_map(G4)
    fits = [(mp, pat) for _, mp in label_maps(G4) for pat in PATS if not entries_ok(G4, raw, mp, cj, pat)]
    report("control: two values of D4 exchanged are detected", all(mismatches(G4, raw, mp, cj, pat) for mp, pat in fits),
           f"{s1} <-> {s2}, {len(fits)} fits")
print("FAIL" if FAIL else "all checks passed")
assert not FAIL