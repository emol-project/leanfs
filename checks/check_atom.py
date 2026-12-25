# The atomic shells d^n, f^n, (3/2)^n, (5/2)^n, (7/2)^n: the tables of cfp (tools/gen_cfp_f.py, gen_cfp_j.py, cfp_d.json) and
# of the one- and two-body elements (tools/gen_atomops.py). Standard library only; every comparison is exact (signed
# squares of rational numbers).
#  1. the cfp are orthonormal between any two states with the same quantum numbers: sum over the parents = delta n [S][L];
#  2. two electrons of a shell have kappa + k even (J even): the recoupled products vanish for the others. This ties
#     the phases of n - 2 -> n - 1 -> n together;
#  3. the stored tables are recomputed from the cfp; closed values: U^1 = L, V^(10) = S, the Coulomb terms of d^2 and f^2
#     (Condon and Shortley), (7/2)^3 (de-Shalit and Talmi), some cfp of f^n from Nielson and Koster;
#  4. the same elements from determinants (no cfp): all of f^2, f^3 and a sample of f^4 ... f^7;
#  5. selection rules of Racah: U^1, U^3, U^5 keep the seniority and W, U^1 and U^5 keep U (generators of SO(7), G2);
#  6. the Coulomb energy of f^n from the cfp pairs equals the one from U^k (two-body against one-body route);
#  7. control: one sign of a cfp changed breaks 2; the squares of 1 do not see it, the products do.
# Usage: python3 check_atom.py   (about four minutes)
import json
import math
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_cfp_f as GF  # noqa: E402
from atom import Shell, add, mul, sixj, ssq, threej0, val  # noqa: E402

TAB = os.path.join(ROOT, "tables", "lf")
FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(label)


NAMES = ["j3_2", "j5_2", "j7_2", "d", "f"]
SH = {n: Shell(os.path.join(TAB, f"cfp_{n}.json")) for n in NAMES}


def dim(sh, x):
    S, Lx = sh.am(x)
    return (S + 1) * (Lx + 1)


# ---------------------------------------------------------------- 1. orthonormal
def orth(sh):
    cnt = bad = 0
    for n, X in sh.states.items():
        if n == 0:
            continue
        for i, x in enumerate(X):
            for y in X[i:]:
                if sh.am(x) != sh.am(y):
                    continue
                P, Q = sh.R(n, x), sh.R(n, y)
                try:
                    s = add([mul(P[z], Q[z]) for z in P if z in Q])
                except ValueError:
                    s = None
                cnt += 1
                bad += s != (ssq(Fr(n * dim(sh, x))) if x == y else 0)
    return cnt, bad


for nm in NAMES:
    c, b = orth(SH[nm])
    report(f"1. {nm}: the cfp are orthonormal", b == 0, f"{c} pairs of states")


# ---------------------------------------------------------------- 2. antisymmetry
def antisym(sh, lim=None, rng=None):
    ks = [(0, k) for k in range(1, sh.l2 + 1, 2)] if sh.jj else \
        [(ka, k) for ka in (0, 1) for k in range(sh.l2 + 1) if (ka + k) % 2]
    if sh.jj:
        ks = [(k,) for _, k in ks]
    P = [(n, x, y) for n in sh.states if n > 1 for x in sh.states[n] for y in sh.states[n - 2]]
    if lim and len(P) > lim:
        P = rng.sample(P, lim)
    cnt = bad = 0
    for n, x, y in P:
        for k in ks:
            terms = any(z in sh.R(n, x) for z in sh.states[n - 1] if y in sh.R(n - 1, z))
            if not terms:
                continue
            cnt += 1
            try:
                bad += sh.pair(n, x, y, k) != 0
            except ValueError:
                bad += 1
    return cnt, bad


rng = random.Random(5)
for nm in NAMES:
    c, b = antisym(SH[nm], 6000, rng)
    report(f"2. {nm}: no pairs with the wrong symmetry", b == 0, f"{c} products")

# ---------------------------------------------------------------- 3. stored tables and closed values
for nm in NAMES:
    sh = SH[nm]
    with open(os.path.join(TAB, f"atomops_{nm}.json"), encoding="utf-8") as fh:
        t = json.load(fh)
    cnt = bad = 0
    for o, rows in t["operators"].items():
        for r in rows if len(rows) < 800 else rng.sample(rows, 800):
            n, i, j, v, s = r
            x = sh.states[n][i]
            if o[0] == "P":
                y = sh.states[n - 2][j]
                w = sh.pair(n, x, y, tuple(int(c) for c in o[1:]))
            else:
                y = sh.states[n][j]
                k = int(o[-1])
                w = {"U": sh.U, "V": sh.V, "F": sh.slater}[o[0]](n, k, x, y)
            cnt += 1
            bad += str(w) != s or abs(val(w) - v) > 1e-9
    report(f"3. {nm}: the table of operators is the one of the cfp", bad == 0, f"{cnt} elements")
bad = cnt = 0
for nm in NAMES:
    sh = SH[nm]
    l2 = sh.l2
    for n, X in sh.states.items():
        for x in X:
            S, Lx = sh.am(x)
            cnt += 1
            bad += sh.U(n, 1, x, x) != Fr(Lx * (Lx + 2) * (Lx + 1), l2 * (l2 + 2) * (l2 + 1))
            bad += n > 0 and sh.U(n, 0, x, x) != Fr(n * n * dim(sh, x), (l2 + 1) * (1 if sh.jj else S + 1))
            if not sh.jj:
                bad += sh.V(n, 0, x, x) != Fr(S * (S + 2) * (S + 1) * (Lx + 1), 4 * (l2 + 1))
report("3. U^1 is L, U^0 the number, V^(10) the spin", bad == 0, f"{cnt} states")
# Condon and Shortley: the coefficients of F_2 = F^2/49, F_4 = F^4/441 (d^2) and F^2/225, F^4/1089, F^6 25/184041 (f^2)
CS = {"d": ((49, 441), {(2, 6): (-8, -9), (2, 2): (7, -84), (0, 8): (4, 1), (0, 4): (-3, 36), (0, 0): (14, 126)}),
      "f": ((225, 1089, Fr(184041, 25)), {(2, 10): (-25, -51, -13), (2, 6): (-10, -33, -286), (2, 2): (45, 33, -1287),
                                          (0, 12): (25, 9, 1), (0, 8): (-30, 97, 78), (0, 4): (19, -99, 715),
                                          (0, 0): (60, 198, 1716)})}
bad = 0
for nm, (u, T) in CS.items():
    sh = SH[nm]
    for x in sh.states[2]:
        for i, q in enumerate(T[sh.am(x)]):
            bad += sh.slater(2, 2 * i + 2, x, x) != ssq(Fr(q) / u[i])
report("3. the Coulomb terms of d^2 and f^2", bad == 0)
sh = SH["j7_2"]
want = {(3, 15): {(2, 8): (5, 22), (2, 12): (17, 22)}, (1, 7): {(0, 0): (1, 4), (2, 4): (5, 36), (2, 8): (1, 4), (2, 12): (13, 36)}}
report("3. (7/2)^3 J = 15/2 and 7/2", all({y: abs(r) / (3 * (x[1] + 1)) for y, r in sh.R(3, x).items()} ==
                                           {y: Fr(*q) for y, q in w.items()} for x, w in want.items()))
# f^n of Nielson and Koster (1963): (term, parent): signed square of the cfp; a term is numbered in the order of the table
LET = "SPDFGHIKLMNOQ"


def named(sh, n):
    cnt, out, seen = {}, {}, {}
    for x in sh.states[n]:
        cnt[sh.am(x)] = cnt.get(sh.am(x), 0) + 1
    for x in sh.states[n]:
        q = sh.am(x)
        seen[q] = seen.get(q, 0) + 1
        out[f"{q[0] + 1}{LET[q[1] // 2]}" + (str(seen[q]) if cnt[q] > 1 else "")] = x
    return out


NK = [(3, "4G", "3F", "-2/9"), (4, "1L2", "2K", "-21/52"), (5, "4G1", "5D", "-55/672"), (5, "4G1", "5F", "1/32"),
      (5, "4G3", "3G2", "11638/77175"), (6, "5H2", "4G4", "7/110"), (7, "6P", "7F", "-1/6"), (7, "2G6", "3P3", "13/196"),
      (7, "2G6", "1D4", "1/49")]
bad = []
for n, c, p, s in NK:
    sh = SH["f"]
    x, y = named(sh, n)[c], named(sh, n - 1)[p]
    if sh.R(n, x).get(y, 0) / (n * dim(sh, x)) != Fr(s):
        bad.append((n, c, p, s, str(sh.R(n, x).get(y, 0) / (n * dim(sh, x)))))
report("3. cfp of f^n as printed by Nielson and Koster, with their signs", not bad, str(bad) if bad else f"{len(NK)} values")


# ---------------------------------------------------------------- 4. determinants
ST = GF.states(7)
COMP = {k: GF.tensor(k) for k in (2, 4, 6, 1, 3)}


def apply1(k, q, sig, v):
    """sum over the electrons of (component q of the tensor, not normalized) (x) (sigma of the spin, None: 1)"""
    M = COMP[k][k - q]
    out = {}
    for s0 in (0, 1):
        for s1 in (0, 1):
            f = (1 if s0 == s1 else 0) if sig is None else {1: s0 == 1 and s1 == 0, -1: s0 == 0 and s1 == 1}.get(
                sig, False) if sig else (Fr(1 - 2 * s0, 2) if s0 == s1 else 0)
            if not f:
                continue
            for a in range(7):
                w = GF.ann(a + 7 * s0, v)
                if w:
                    for b in range(7):
                        if M[b][a]:
                            GF.axpy(out, GF.cre(b + 7 * s1, w), M[b][a] * f)
    return out


def tj(j1, m1, j2, m2, j3, m3):
    """signed square of (-1)^(j1-m1) (j1 j2 j3; -m1 m2 m3), doubled: <j1 m1|T^(j2)_m2|j3 m3> for the reduced element 1"""
    # Edmonds (5.4.1), (3.7.3): <j1 m1|T|j3 m3> = <j3 m3 j2 m2|j1 m1> / sqrt(2 j1 + 1) for integer j2
    a, s = GF.cg2(j3, m3, j2, m2, j1, m1)
    return s * a / (j1 + 1)


def direct(n, k, spin, x, y):
    """the reduced element of U^k or V^(1k) from the highest weight vectors, signed square; None: not reached"""
    (S, Lx), (T, Ly) = (x[1], 2 * x[2]), (y[1], 2 * y[2])
    q = (Lx - Ly) // 2
    sg = (S - T) // 2
    if abs(q) > k or abs(sg) > 1:
        return None
    g = tj(Lx, Lx, 2 * k, 2 * q, Ly, Ly)
    h = tj(S, S, 2, 2 * sg, T, T) if spin else (Fr(1) if S == T else Fr(0))
    if g == 0 or h == 0:
        return None
    # the normalization of the component, from one electron
    M = COMP[k][k - q]
    one = None
    for a in range(7):
        for b in range(7):
            if M[b][a]:
                w = tj(6, 6 - 2 * b, 2 * k, 2 * q, 6, 6 - 2 * a)
                one = ssq(M[b][a]) * Fr(GF.BIN[a], GF.BIN[b]) / w
    if spin:
        sp = {0: (1, 1, Fr(1, 2)), 1: (1, -1, Fr(1)), -1: (-1, 1, Fr(1))}[sg]
        one = mul(one, ssq(sp[2]) / (tj(1, sp[0], 2, 2 * sg, 1, sp[1]) * Fr(3, 2)))
    (X, NX), (Y, NY) = ST[n][x], ST[n][y]
    amp = GF.dot(X, apply1(k, q, sg if spin else None, Y))
    return ssq(amp) / (NX * NY) / mul(g, h, one)


back = {tuple(GF.label(x)): x for n in ST for x in ST[n]}
sh = SH["f"]
for spin, nm in ((False, "U^k"), (True, "V^(1k)")):
    cnt = bad = nz = 0
    ks = (2, 4, 6) if not spin else (1, 3)
    for n in range(1, 8):
        P = [(x, y, k) for x in sh.states[n] for y in sh.states[n] for k in ks]
        if n > 3:
            P = rng.sample(P, min(len(P), 1500 if n < 6 else 1000))
        for x, y, k in P:
            if sh.am(x)[0] != sh.am(y)[0] and not spin:
                continue
            d = direct(n, k, spin, back[x], back[y])
            if d is None:
                continue
            w = (sh.V if spin else sh.U)(n, k, x, y)
            cnt += 1
            nz += w != 0
            bad += w != d
    report(f"4. f^n: {nm} from the determinants", bad == 0, f"{cnt} elements, {nz} not zero")

# ---------------------------------------------------------------- 5. selection rules
cnt = bad = 0
for n in range(1, 8):
    X = sh.states[n]
    for i, x in enumerate(X):
        for y in X[i:]:
            if sh.am(x)[0] != sh.am(y)[0]:
                continue
            for k in (1, 3, 5):
                if x[0] != y[0] or x[3] != y[3] or (k != 3 and x[4] != y[4]):
                    cnt += 1
                    bad += sh.U(n, k, x, y) != 0
report("5. U^1, U^3, U^5 keep v and W; U^1, U^5 keep U", bad == 0, f"{cnt} zeros")


# ---------------------------------------------------------------- 6. the Coulomb energy by pairs
def by_pairs(sh, n, k, x, y):
    """1/2 sum over the pair terms of <x||P||z> <y||P||z> f_k(term) / ([S][L])"""
    l = sh.l2 // 2
    c2 = abs(threej0(l, k, l)) * (2 * l + 1) ** 2
    out = []
    for K in range(2 * l + 1):
        e6 = sixj(2 * l, 2 * l, 2 * k, 2 * l, 2 * l, 2 * K)
        e = mul(Fr((-1) ** K), e6, c2 * c2)                # (l l K | f_k | l l K) = (-1)^K <l||C^k||l>^2 {l l k; l l K}
        for z in sh.states[n - 2]:
            out.append(mul(sh.pair(n, x, z, (K % 2, K)), sh.pair(n, y, z, (K % 2, K)), e) / (4 * dim(sh, x) ** 2))
    return add(out)


for nm in ("d", "f"):
    sh = SH[nm]
    cnt = bad = 0
    for n in range(2, 6 if nm == "d" else 8):
        P = [(x, y) for i, x in enumerate(sh.states[n]) for y in sh.states[n][i:] if sh.am(x) == sh.am(y)]
        for x, y in P if n < 6 else rng.sample(P, 60):
            for k in range(2, sh.l2 + 1, 2):
                cnt += 1
                bad += by_pairs(sh, n, k, x, y) != sh.slater(n, k, x, y)
    report(f"6. {nm}: the Coulomb energy from the pairs", bad == 0, f"{cnt} elements")

# ---------------------------------------------------------------- 7. control
sh = Shell(os.path.join(TAB, "cfp_j7_2.json"))
key = (4, sh.states[4][3])
z = next(iter(sh.par[key]))
sh.par[key][z] = -sh.par[key][z]
report("7. control: one sign changed is seen by 1 or 2", antisym(sh)[1] > 0, f"{antisym(sh)[1]} products do not vanish")
sh = Shell(os.path.join(TAB, "cfp_f.json"))
x = named(sh, 5)["2F6"]
z = next(iter(sh.par[(5, x)]))
sh.par[(5, x)][z] = -sh.par[(5, x)][z]
report("7. control: the same in f^5", orth(sh)[1] > 0 or antisym(sh)[1] > 0)

print("FAILURES", len(FAIL))
sys.exit(1 if FAIL else 0)
