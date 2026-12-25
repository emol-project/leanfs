#!/usr/bin/env python3
"""Coefficients of fractional parentage of the f shell, f^n, n = 1 .. 7, in exact arithmetic: tables/lf/cfp_f.json
(format `leanfs-table/1`, kind "cfp"). Standard library only, deterministic.

States [v, 2S, 2L, W, U, tau], W and U as strings ("211", "21"). Everything is rational until the last step:
  * The orbitals are e_k = x^(6-k) y^k (m = 3 - k), so L-, L+ have integer matrices and |e_k|^2 = 1 / C(6, k);
    the Fock space has the determinants of the 14 e_(k, sigma), the order is spin up first, then k = 0 .. 6.
  * A primitive state of seniority v is a vector of n = v electrons with M_L = L, M_S = S killed by L+, S+ and the pair
    annihilation operator; n = v + 2 p : P+^p applied to it, P+ = sum (-1)^k C(6, k) a+_(k up) a+_(6-k down).
  * U = (u1 u2), the irrep of G2, by the Casimir operator of G2 (ranks 1 and 5 of the one-electron tensors, dual bases of
    the trace form on the seven orbitals), eigenvalue (u1^2 + u1 u2 + u2^2 + 5 u1 + 4 u2) / 3; W = (w1 w2 w3), the irrep
    of SO(7), from v and S: W = (2^a 1^b), a = v/2 - S, b = min(2S, 7 - v).
  * tau = 1, 2 numbers the states that (v, S, L, W, U) leave together (Racah's tau). The split is arbitrary; the one of
    the tables of Nielson and Koster (Spectroscopic coefficients for the p^n, d^n, and f^n configurations, 1963) is used:
    with w1, w2 the solutions in reduced row echelon form (determinants in lexicographic order), w2 made orthogonal to w1,
    and the first determinant of each made positive, tau = 1 is w1 + r w2 with the rational r of TAU, tau = 2 the rest.
  * Sign of a state: SIGN, so that the cfps have the signs of the same book; the sign does not change along P+^p.
    TAU and SIGN were solved from the printed values (tools/README.md); every number of the table is computed here.
The reduced element is, as in tables/cfp_d.json (LeanFS `IsCfpN`, the new electron coupled first),
    R(x, x0) = sqrt((2S+1)(2L+1)) <x, M_L = L, M_S = S|(a+ (x) x0)_(L S)>,   sum over the parents of R^2 = n (2S+1)(2L+1).
It is read off the highest weight vectors only: <x|a+_(m sigma)|x0> with M0 = L0, S0 is one Clebsch-Gordan coefficient times
it, and that coefficient is not zero. The table has the signed squares (exact rationals) and the values.
In the usual normalization the cfp of Nielson and Koster is (f^(n-1) x0|}f^n x) = R / sqrt(n (2S+1)(2L+1)).
For n > 7 use the particle-hole relation (LeanFS `LS.ln_normalized`).
Usage: python tools/gen_cfp_f.py [--nmax=7]
"""
import itertools
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402

OUT = os.path.join(ROOT, "tables", "lf", "cfp_f.json")
TL = 6                                           # 2 l
ND = TL + 1
BIN = [math.comb(TL, k) for k in range(ND)]
W_U = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)]


def popcount(x):
    return bin(x).count("1")


def below(mask, i):
    return -1 if popcount(mask & ((1 << i) - 1)) & 1 else 1


def ann(i, v):
    b = 1 << i
    return {m ^ b: c * below(m, i) for m, c in v.items() if m & b}


def cre(i, v):
    b = 1 << i
    return {m | b: c * below(m, i) for m, c in v.items() if not m & b}


def axpy(out, v, c=1):
    for m, x in v.items():
        y = out.get(m, 0) + c * x
        if y:
            out[m] = y
        else:
            out.pop(m, None)
    return out


def onebody(M, v):
    """sum M[k'][k] a+_(k' s) a_(k s), M acting on the orbitals e_k."""
    out = {}
    for k in range(ND):
        for s in (0, 1):
            w = ann(k + ND * s, v)
            if w:
                for k2 in range(ND):
                    if M[k2][k]:
                        axpy(out, cre(k2 + ND * s, w), M[k2][k])
    return out


def mmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(ND)) for j in range(ND)] for i in range(ND)]


def comm(A, B):
    P, Q = mmul(A, B), mmul(B, A)
    return [[p - q for p, q in zip(r, s)] for r, s in zip(P, Q)]


LP = [[k if k2 == k - 1 else 0 for k in range(ND)] for k2 in range(ND)]
LM = [[TL - k if k2 == k + 1 else 0 for k in range(ND)] for k2 in range(ND)]


def tensor(rank):
    """The components u_0 .. u_(2 rank) (m = rank .. -rank) of the one-electron tensor of this rank: u_0 commutes with
    L+, u_(i+1) = [L-, u_i]."""
    # u_0 e_k = c_k e_(k - rank), (k - rank) c_k = k c_(k-1) from [L+, u_0] = 0
    U = [[Fr(0)] * ND for _ in range(ND)]
    c = Fr(1)
    for k in range(rank, ND):
        if k > rank:
            c = c * k / (k - rank)
        U[k - rank][k] = c
    out = [U]
    for _ in range(2 * rank):
        out.append(comm(LM, out[-1]))
    return out


def casimir(ranks):
    """[(X, Y)] with C = sum X Y, the dual bases of the trace form on the orbitals."""
    out = []
    for r in ranks:
        T = tensor(r)
        for i, X in enumerate(T):
            Y = T[2 * r - i]
            t = sum(mmul(X, Y)[j][j] for j in range(ND))
            out.append((X, [[v / t for v in row] for row in Y]))
    return out


CG2 = casimir((1, 5))
# (v, 2S, L): r of the tau split, see the docstring (tau = 1 is w1 + r w2 up to the sign)
TAU = {(5, 1, 3): Fr(19, 11), (5, 1, 5): Fr(40472, 221), (5, 1, 6): Fr(-46, 7), (5, 1, 7): Fr(-240035, 46189),
       (6, 0, 4): Fr(8418, 7771), (6, 0, 6): Fr(-407507, 182400), (6, 0, 8): Fr(87, 40), (6, 2, 3): Fr(9471, 340),
       (6, 2, 5): Fr(40472, 221), (6, 2, 6): Fr(-46, 7), (6, 2, 7): Fr(-240035, 46189), (7, 1, 4): Fr(8418, 7771),
       (7, 1, 6): Fr(-407507, 182400), (7, 1, 8): Fr(87, 40)}
# v: signs of the states of seniority v, in the order of the table, relative to a positive coefficient of w1
SIGN = {0: "+", 1: "+", 2: "++++++", 3: "+---+--+--+--+-+", 4: "---++++--+--++--+-+-+-+--+--++-++---+-+-",
        5: "+-+--+++--++--+-+-+-+--+-++-+-+-+-++-++++--+-++++-+-+---",
        6: "++-+--++-+-++-+--+-+-+-+--+----++-+----+-+-+++-+--+-+-+++-+--+++-+++-++-",
        7: "+++++-++--+--+++-+-++--+-+-+---+-++---+---+--+"}


def apply_cas(C, v):
    out = {}
    for X, Y in C:
        axpy(out, onebody(X, onebody(Y, v)))
    return out


def splus(v):
    out = {}
    for k in range(ND):
        axpy(out, cre(k, ann(k + ND, v)))
    return out


def pair_ann(v):
    out = {}
    for k in range(ND):
        axpy(out, ann(TL - k + ND, ann(k, v)), Fr((-1) ** k, BIN[k]))
    return out


def pair_cre(v):
    out = {}
    for k in range(ND):
        axpy(out, cre(k, cre(TL - k + ND, v)), (-1) ** k * BIN[k])
    return out


_g = {}


def gram(m):
    """|det|^2."""
    if m not in _g:
        p = 1
        for i in range(2 * ND):
            if m >> i & 1:
                p *= BIN[i % ND]
        _g[m] = Fr(1, p)
    return _g[m]


def dot(u, v):
    if len(u) > len(v):
        u, v = v, u
    return sum((c * v[m] * gram(m) for m, c in u.items() if m in v), Fr(0))


def nullspace(rows, ncol):
    """Reduced row echelon basis of {x : rows x = 0} (rows: dicts column -> Fraction), free columns in order."""
    piv = {}
    for r in rows:
        r = dict(r)
        while r:
            c = min(r)
            if c not in piv:
                x = r[c]
                piv[c] = {k: v / x for k, v in r.items()}
                break
            x = r[c]
            for k, v in piv[c].items():
                y = r.get(k, 0) - x * v
                if y:
                    r[k] = y
                else:
                    r.pop(k, None)
    for c in sorted(piv, reverse=True):
        r = piv[c]
        for d in sorted(k for k in r if k != c and k in piv):
            x = r.get(d, 0)
            if x:
                for k, v in piv[d].items():
                    y = r.get(k, 0) - x * v
                    if y:
                        r[k] = y
                    else:
                        r.pop(k, None)
    out = []
    for f in range(ncol):
        if f in piv:
            continue
        v = {f: Fr(1)}
        for c, r in piv.items():
            if f in r:
                v[c] = -r[f]
        out.append(v)
    return out


def echelon(vs):
    """Reduced row echelon form of vectors {key: value}, keys in increasing order of `order`."""
    out = []
    for v in vs:
        v = dict(v)
        for p, w in out:
            if p in v:
                axpy(v, w, -v[p])
        if v:
            p = min(v, key=order)
            v = {k: x / v[p] for k, x in v.items()}
            out = [(q, axpy(dict(w), v, -w[p]) if p in w else w) for q, w in out] + [(p, v)]
    return [v for _, v in sorted(out, key=lambda t: order(t[0]))]


def order(m):
    """Determinants as increasing tuples of orbitals."""
    return tuple(i for i in range(2 * ND) if m >> i & 1)


def dets(n, ML, MS2):
    nu = (n + MS2) // 2
    nd = n - nu
    out = []
    for a in itertools.combinations(range(ND), nu):
        for b in itertools.combinations(range(ND), nd):
            if sum(TL // 2 - k for k in a + b) == ML:
                out.append(sum(1 << k for k in a) | sum(1 << (k + ND) for k in b))
    return sorted(out, key=order)


def primitive(v):
    """{(2S, L, U, tau): vector} of the states of seniority v of v electrons."""
    out = {}
    for S2 in range(v, -1, -2):
        for LL in range(0, 13):
            D = dets(v, LL, S2)
            if not D:
                continue
            rows = {}
            for j, m in enumerate(D):
                for tag, f in (("L", lambda x: onebody(LP, x)), ("S", splus), ("P", pair_ann)):
                    for m2, c in f({m: Fr(1)}).items():
                        rows.setdefault((tag, m2), {})[j] = Fr(c)
            basis = [{D[j]: c for j, c in x.items()} for x in nullspace(list(rows.values()), len(D))]
            if not basis:
                continue
            basis = echelon(basis)
            # the Casimir of G2 on this space
            lead = [min(b, key=order) for b in basis]
            M = []
            for b in basis:
                w = apply_cas(CG2, b)
                co = [w.get(p, Fr(0)) for p in lead]
                chk = {}
                for c, bb in zip(co, basis):
                    axpy(chk, bb, c)
                assert chk == w, "the Casimir leaves the space"
                M.append(co)                               # C b_i = sum_j M[i][j] b_j
            left = len(basis)
            for U in W_U:
                ev = Fr(U[0] ** 2 + U[0] * U[1] + U[1] ** 2 + 5 * U[0] + 4 * U[1], 3)
                n = len(basis)
                eq = [{i: M[i][j] - (ev if i == j else 0) for i in range(n) if M[i][j] - (ev if i == j else 0)}
                      for j in range(n)]
                sol = nullspace([r for r in eq if r], n)
                vs = []
                for x in sol:
                    w = {}
                    for i, c in x.items():
                        axpy(w, basis[i], c)
                    vs.append(w)
                vs = echelon(vs)
                orth = []
                for w in vs:
                    w = dict(w)
                    for u in orth:
                        axpy(w, u, -dot(u, w) / dot(u, u))
                    orth.append(w)
                for t, w in enumerate(orth):
                    if w[min(w, key=order)] < 0:
                        w = {m: -c for m, c in w.items()}
                    out[(S2, LL, U, t + 1)] = w
                left -= len(vs)
            assert left == 0, (v, S2, LL, left)
    ks = sorted(out, key=lambda k: key_of((v,) + k))
    assert len(ks) == len(SIGN[v])
    res = {}
    for k, s in zip(ks, SIGN[v]):
        w = out[k]
        if k[:3] + (2,) in out:
            w1, w2, r = out[k[:3] + (1,)], out[k[:3] + (2,)], TAU[(v,) + k[:2]]
            if k[3] == 2:
                r = -dot(w1, w1) / (r * dot(w2, w2))
            w = axpy(dict(w1), w2, r)
        res[k] = w if s == "+" else {m: -c for m, c in w.items()}
    return res


def so7(v, S2):
    a, b = (v - S2) // 2, min(S2, ND - v)
    return tuple([2] * a + [1] * b + [0] * (3 - a - b))


def cg2(j1, m1, j2, m2, J, M):
    """The square of the Clebsch-Gordan coefficient, and its sign (doubled arguments, Racah's formula, exact)."""
    f = math.factorial
    if m1 + m2 != M or not abs(j1 - j2) <= J <= j1 + j2 or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return Fr(0), 0
    pre = Fr((J + 1) * f((j1 + j2 - J) // 2) * f((j1 - j2 + J) // 2) * f((J - j1 + j2) // 2), f((j1 + j2 + J) // 2 + 1))
    pre *= (f((j1 + m1) // 2) * f((j1 - m1) // 2) * f((j2 + m2) // 2) * f((j2 - m2) // 2) * f((J + M) // 2) *
            f((J - M) // 2))
    s = Fr(0)
    for k in range((j1 + j2 + J) // 2 + 1):
        d = [k, (j1 + j2 - J) // 2 - k, (j1 - m1) // 2 - k, (j2 + m2) // 2 - k, (J - j2 + m1) // 2 + k,
             (J - j1 - m2) // 2 + k]
        if min(d) >= 0:
            s += Fr((-1) ** k, math.prod(f(x) for x in d))
    return pre * s * s, (s > 0) - (s < 0)


def states(nmax=7):
    """{n: {(v, 2S, L, U, tau): (vector, norm^2)}}"""
    st = {n: {} for n in range(nmax + 1)}
    for v in range(nmax + 1):
        for (S2, LL, U, t), w in primitive(v).items():
            n = v
            while n <= nmax:
                st[n][(v, S2, LL, U, t)] = (w, dot(w, w))
                n += 2
                if n <= nmax:
                    w = pair_cre(w)
    return st


def key_of(x):
    """The order of the states in the table: by S (largest first), L, v, W, U, tau."""
    return (-x[1], x[2], x[0], so7(x[0], x[1]), x[3], x[4])


def reduced(x, X, x0, X0):
    """(sign, R^2) of the reduced element between a child and a parent (labels, (vector, norm^2))."""
    _, S2, LL, _, _ = x
    _, T2, K, _, _ = x0
    m, s2 = LL - K, S2 - T2
    if abs(m) > TL // 2 or abs(s2) != 1 or not abs(K - TL // 2) <= LL <= K + TL // 2:
        return 0, Fr(0)
    k = TL // 2 - m
    amp = dot(X[0], cre(k + (0 if s2 == 1 else ND), X0[0]))
    if amp == 0:
        return 0, Fr(0)
    a, sa = cg2(TL, 2 * m, 2 * K, 2 * K, 2 * LL, 2 * LL)
    b, sb = cg2(1, s2, T2, T2, S2, S2)
    r2 = amp * amp * BIN[k] / (X[1] * X0[1]) / (a * b) * (S2 + 1) * (2 * LL + 1)
    return (1 if amp > 0 else -1) * sa * sb, r2


def label(x):
    v, S2, LL, U, t = x
    return [v, S2, 2 * LL, "".join(map(str, so7(v, S2))), "".join(map(str, U)), t]


def main(argv):
    nmax = next((int(a[7:]) for a in argv if a.startswith("--nmax=")), 7)
    st = states(nmax)
    t = {"format": L.FORMAT, "kind": "cfp", "name": "f shell",
         "description": "Reduced elements <f^n x || a+ || f^(n-1) x0>; labels [v, 2S, 2L, W, U, tau]",
         "convention": __doc__.split("Usage:")[0].strip(), "generator": "tools/gen_cfp_f.py",
         "lean": ["Electrons", "Holes", "Seniority", "SeniorityConv", "GramCfp"],
         "shell": {"group": "SO(3) x SU(2)", "l": 3, "s": "1/2"}, "labels": ["v", "2S", "2L", "W", "U", "tau"],
         "states": {}, "cfp": []}
    for n in range(nmax + 1):
        ks = sorted(st[n], key=key_of)
        t["states"][str(n)] = [label(x) for x in ks]
        cnt = 0
        for x in ks if n else []:
            tot = Fr(0)
            for x0 in sorted(st[n - 1], key=key_of):
                s, r2 = reduced(x, st[n][x], x0, st[n - 1][x0])
                if s:
                    tot += r2
                    cnt += 1
                    t["cfp"].append({"n": n, "child": label(x), "parent": label(x0), "value": s * math.sqrt(r2),
                                     "value_ssq": ("-" if s < 0 else "") + str(r2)})
            assert tot == n * (x[1] + 1) * (2 * x[2] + 1), (n, x, tot)
        print(f"f^{n}: {len(ks)} terms, {cnt} elements", flush=True)
    L.dump(t, OUT)
    print(os.path.getsize(OUT) // 1024, "kB")


if __name__ == "__main__":
    main(sys.argv[1:])
