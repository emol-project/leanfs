#!/usr/bin/env python3
"""The d shell of LS coupling: tables/lf/shellops_d.json on determinants, and its agreement with cfp_d.json (hexpr R37;
docs/SHELL_ENGINE.md, sections 23 and 25; tools/gen_lsn.py; kernel certificate LeanFS/TabLSD.lean).

1. The labels: in every n the labels [v, 2S, 2L] are all different, and the sum of (2S + 1)(2L + 1) is C(10, n).
2. shellops_d: the states built from the elements of a+ on the 1024 determinants of the orbitals |2 m> x spin are
   orthonormal, as many as the determinants, and every component of a+_(m s) has the matrix elements
   <2 m L' ML'|L ML> <1/2 s S' MS'|S MS> R; every component of every operator (a~ with
   a~_(m s) = (-1)^(2 - m + 1/2 - s) a_(-m,-s), the coupled products of two, X on the left) built on determinants has
   between these states <kL muL L' ML'|L ML> <kS muS S' MS'|S MS> R with the numbers of the table, every zero included.
3. cfp_d.json (n <= 7) is sqrt((2S + 1)(2L + 1)) times the elements of a+ of shellops_d, exactly (both ways).
4. The label v: (a) on determinants, the quasi-spin Q^2 of every state is Q(Q + 1) with Q = (5 - v)/2; (b) from the
   table alone, the product of the (0, 0) components of CC and AA on the terms of n electrons is diagonal and equal to
   kappa (Q(Q + 1) - Qz(Qz - 1)), Qz = (n - 5)/2, with one constant kappa for all terms; for every n this number differs
   between the values of v, so it fixes v.
Controls (must fail): one changed sign in a+ of shellops_d; one changed sign in a product of shellops_d; one changed
label v.  Needs numpy.
"""
import itertools
import json
import math
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from gen_shellops_j import cg  # noqa: E402

FAIL = []
LF = os.path.join(ROOT, "tables", "lf")
L_ = 2
E = 2 * L_
M = 2 * (E + 1)        # orbitals u = t + 5 t', t = 2 - m, t' = 1/2 - s


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def load(p):
    with open(p, encoding="utf-8") as fh:
        return json.load(fh)


def ssq(s):
    x = Fr(s)
    return math.copysign(math.sqrt(abs(x)), x)


def dim(t):
    return (t[1] + 1) * (t[2] + 1)


memo = {}


def Cg(k, jp, jc):
    """<k t, jp mp|jc mc> as [t, mc, mp], doubled, counts from the top"""
    if (k, jp, jc) not in memo:
        memo[k, jp, jc] = np.array([[[cg(k, jp, (k + jp - jc) // 2, t, mp, mc) if (k + jp - jc) % 2 == 0 and
                                      abs(k - jp) <= jc <= k + jp else 0.0 for mp in range(jp + 1)]
                                     for mc in range(jc + 1)] for t in range(k + 1)], dtype=float)
    return memo[k, jp, jc]


DET = [[sum(1 << i for i in c) for c in itertools.combinations(range(M), n)] for n in range(M + 1)]
IX = [{d: i for i, d in enumerate(x)} for x in DET]


def cre(u, n):
    A = np.zeros((len(DET[n + 1]), len(DET[n])))
    for i, d in enumerate(DET[n]):
        if not d >> u & 1:
            A[IX[n + 1][d | 1 << u], i] = (-1) ** bin(d & ((1 << u) - 1)).count("1")
    return A


CR = {(u, n): cre(u, n) for u in range(M) for n in range(M)}


def offs(ts):
    o, k = {}, 0
    for t in ts:
        o[t] = k
        k += dim(t)
    return o, k


def element(k, X, n, n1, T, comp):
    """the matrix of the component comp = (t, t') of the operator X (ranks k = (2S, 2L)) from n to n1 electrons"""
    (oc, dc), (op, dp) = offs(T[n1]), offs(T[n])
    Mx = np.zeros((dc, dp))
    for (n0, c, p), x in X.items():
        if n0 == n:
            Mx[oc[c]:oc[c] + dim(c), op[p]:op[p] + dim(p)] += x * np.kron(Cg(k[1], p[2], c[2])[comp[0]],
                                                                           Cg(k[0], p[1], c[1])[comp[1]])
    return Mx


def states(T, A):
    """psi[n]: columns the states (terms in order, components (ML, MS), ML outer) on the determinants; errors"""
    psi, e1, e2 = [np.ones((1, 1))], 0.0, 0.0
    for n in range(M):
        el = [element((1, E), A, n, n + 1, T, (u % (E + 1), u // (E + 1))) for u in range(M)]
        im = [CR[u, n] @ psi[n] for u in range(M)]
        new = sum(a @ b.T for a, b in zip(im, el)) / (n + 1)
        if new.shape[0] != new.shape[1]:
            return psi, 9.0, 9.0
        e1 = max(e1, abs(new.T @ new - np.eye(new.shape[1])).max())
        e2 = max(e2, max(abs(a - new @ b).max() for a, b in zip(im, el)))
        psi.append(new)
    return psi, e1, e2


def table_ops(ops):
    out = []
    for o, op in enumerate(ops["ops"]):
        X = {}
        for e in ops["elements"]:
            if e["o"] == o:
                X[e["ket"][0], tuple(e["bra"][1:]), tuple(e["ket"][1:])] = e["value"]
        out.append(X)
    return out


def run(ops):
    T = {int(n): [tuple(s) for s in v] for n, v in ops["states"].items()}
    X = table_ops(ops)
    psi, e1, e2 = states(T, X[0])
    werr, cnt = 0.0, 0
    if e1 > 1e-9 or e2 > 1e-9:
        return psi, e1, e2, 9.0, 0
    one = {}
    for n in range(M + 1):
        for t in range(E + 1):
            for s in range(2):
                if n < M:
                    one["C", t, s, n] = psi[n + 1].T @ CR[t + (E + 1) * s, n] @ psi[n]
                if n > 0:
                    one["A", t, s, n] = (-1) ** (t + s) * (psi[n - 1].T @ CR[(E - t) + (E + 1) * (1 - s), n - 1].T @ psi[n])
    for o, op in enumerate(ops["ops"]):
        k, dn = (op["2kS"], op["2kL"]), op["dn"]
        for n in range(M + 1):
            n1 = n + dn
            if not 0 <= n1 <= M:
                continue
            for comp in itertools.product(range(k[1] + 1), range(k[0] + 1)):
                if op["op"] in ("C", "A"):
                    if (op["op"], comp[0], comp[1], n) not in one:
                        continue
                    Mx = one[op["op"], comp[0], comp[1], n]
                else:
                    x, y = op["op"]
                    ny = n + (1 if y == "C" else -1)
                    if not 0 <= ny <= M or (x, 0, 0, ny) not in one or (y, 0, 0, n) not in one:
                        continue
                    Mx = 0
                    for a in range(E + 1):
                        for b in range(E + 1):
                            f = cg(E, E, (2 * E - k[1]) // 2, a, b, comp[0])
                            if not f:
                                continue
                            for a1 in range(2):
                                for b1 in range(2):
                                    g = cg(1, 1, (2 - k[0]) // 2, a1, b1, comp[1])
                                    if g:
                                        Mx = Mx + f * g * (one[x, a, a1, ny] @ one[y, b, b1, n])
                if np.isscalar(Mx):
                    continue
                werr = max(werr, abs(Mx - element(k, X[o], n, n1, T, comp)).max())
            cnt += sum(1 for q in X[o] if q[0] == n)
    return psi, e1, e2, werr, cnt


def quasi(psi, T):
    """the largest error of <Q^2> = Q(Q + 1), Q = (5 - v)/2, over the states, on determinants;
    Q+ = (1/2) sum (-1)^(l - m + 1/2 - s) a+_(m s) a+_(-m, -s), Q- its adjoint, Qz = (n - 5)/2"""
    Qp = {}
    for n in range(M - 1):
        Qp[n] = sum((-1) ** (t + s) * 0.5 * (CR[t + (E + 1) * s, n + 1] @ CR[(E - t) + (E + 1) * (1 - s), n])
                    for t in range(E + 1) for s in range(2))
    err = 0.0
    for n in range(M + 1):
        Qz = (n - (E + 1)) / 2
        Q2 = np.eye(len(DET[n])) * (Qz * Qz - Qz)
        if n >= 2:
            Q2 = Q2 + Qp[n - 2] @ Qp[n - 2].T
        S = psi[n].T @ Q2 @ psi[n]
        o, _ = offs(T[n])
        want = np.zeros(S.shape)
        for c in T[n]:
            Q = (E + 1 - c[0]) / 2
            for i in range(dim(c)):
                want[o[c] + i, o[c] + i] = Q * (Q + 1)
        err = max(err, abs(S - want).max())
    return err


def quasi_table(ops):
    """the product of the (0, 0) components of CC and AA on the terms: diagonal, kappa (Q(Q+1) - Qz(Qz-1))"""
    T = {int(n): [tuple(s) for s in v] for n, v in ops["states"].items()}
    X = table_ops(ops)
    ix = {(op["op"], op["2kS"], op["2kL"]): o for o, op in enumerate(ops["ops"])}
    CC, AA = X[ix["CC", 0, 0]], X[ix["AA", 0, 0]]
    off, kap, sep = 0.0, [], True
    for n in range(2, M + 1):
        P = np.zeros((len(T[n]), len(T[n])))
        for i, c in enumerate(T[n]):
            for j, p in enumerate(T[n]):
                P[i, j] = sum(CC.get((n - 2, c, q), 0) * AA.get((n, q, p), 0) for q in T[n - 2])
        off = max(off, abs(P - np.diag(np.diag(P))).max())
        Qz = (n - (E + 1)) / 2
        vals = {}
        for i, c in enumerate(T[n]):
            Q = (E + 1 - c[0]) / 2
            f = Q * (Q + 1) - Qz * (Qz - 1)
            if abs(f) > 1e-12:
                kap.append(P[i, i] / f)
            else:
                off = max(off, abs(P[i, i]))
            vals.setdefault(c[0], set()).add(round(P[i, i], 9))
        sep = sep and all(len(v) == 1 for v in vals.values()) and len({next(iter(v)) for v in vals.values()}) == len(vals)
    return off, max(kap) - min(kap), kap[0], sep


def main():
    ops = load(os.path.join(LF, "shellops_d.json"))
    T = {int(n): [tuple(s) for s in v] for n, v in ops["states"].items()}
    lab = all(len(set(T[n])) == len(T[n]) for n in T)
    dims = all(sum(dim(c) for c in T[n]) == math.comb(M, n) for n in range(M + 1))
    ok(f"1. labels [v, 2S, 2L] all different in every n, sum of (2S+1)(2L+1) = C(10, n): {[len(T[n]) for n in sorted(T)]}",
       lab and dims and sorted(T) == list(range(M + 1)))

    psi, e1, e2, werr, cnt = run(ops)
    ok(f"2. shellops_d: 1024 states orthonormal {e1:.1e}; every component of a+ {e2:.1e}", max(e1, e2) < 1e-11)
    ok(f"2. shellops_d: {len(ops['ops'])} operators, {cnt} elements, every component on determinants: {werr:.1e}",
       werr < 1e-11 and cnt == len(ops["elements"]))
    exact = max(abs(ssq(e["value_ssq"]) - e["value"]) for e in ops["elements"])
    ok(f"2. the exact squares agree with the decimals: {exact:.1e}", exact < 1e-12)

    cfp = load(os.path.join(LF, "cfp_d.json"))
    tab = {(x["n"], tuple(x["child"]), tuple(x["parent"])): Fr(x["value_ssq"]) for x in cfp["cfp"]}
    ad = {(e["bra"][0], tuple(e["bra"][1:]), tuple(e["ket"][1:])): Fr(e["value_ssq"]) * dim(e["bra"][1:])
          for e in ops["elements"] if e["o"] == 0 and e["bra"][0] <= 7}
    ok(f"3. cfp_d.json ({len(tab)}) = sqrt((2S+1)(2L+1)) x a+ of shellops_d (n <= 7), exactly, signs included",
       tab == ad)

    q = quasi(psi, T)
    ok(f"4a. quasi-spin on determinants: <Q^2> = Q(Q+1), Q = (5 - v)/2, for every state: {q:.1e}", q < 1e-10)
    off, spread, kap, sep = quasi_table(ops)
    ok(f"4b. (CC)^00 (AA)^00 on the terms: off the diagonal {off:.1e}; kappa = {kap:.6f} for all terms "
       f"(spread {spread:.1e}); it separates the values of v in every n: {sep}", off < 1e-12 and spread < 1e-12 and sep)

    # controls
    bad = json.loads(json.dumps(ops))
    i = next(i for i, e in enumerate(bad["elements"]) if e["o"] == 0 and e["ket"][0] == 3 and e["bra"][2] == 2)
    bad["elements"][i]["value"] = -bad["elements"][i]["value"]
    _, e1, e2, _, _ = run(bad)
    ok(f"control: one changed sign in a+ of shellops_d fails ({max(e1, e2):.2f})", max(e1, e2) > 1e-3)
    bad = json.loads(json.dumps(ops))
    i = next(i for i, e in enumerate(bad["elements"]) if bad["ops"][e["o"]]["op"] == "CA" and e["ket"][0] == 4)
    bad["elements"][i]["value"] = -bad["elements"][i]["value"]
    _, _, _, werr, _ = run(bad)
    ok(f"control: one changed sign in a product of shellops_d fails ({werr:.2f})", werr > 1e-3)
    T2 = {n: list(v) for n, v in T.items()}
    j = next(j for j, c in enumerate(T2[4]) if c[0] == 4)
    c = T2[4][j]
    T2[4][j] = (2,) + c[1:] if (2,) + c[1:] not in T2[4] else (0,) + c[1:]
    q = quasi(psi, T2)
    ok(f"control: one changed label v fails the quasi-spin ({q:.2f})", q > 1e-3)

    print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
