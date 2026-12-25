#!/usr/bin/env python3
"""Shells cut at N electrons with operators of a rank and the blocks of J (docs/SHELL_ENGINE.md section 2, "Shells cut
at N electrons", "Operators with a rank"; section 26, item 7; Lean SymCut.cut_lin, cut_basis; hexpr R40, item 2).

Shells l^n of LS coupling cut at two electrons: the states (n, 2S, 2L) of n <= 2, the elements of a+, a~ from the closed
formulas (LSPair, tools/lsn.closed), the products of section 2 by the product formula over the kept states only.
 1. Cut against whole, exactly: p and d, every product of section 2, every rank, between states with n <= 2.
 2. Reduced elements of tensor operators of every rank, one-electron (a+_a a~_d)^(kappa k) and two-electron
    ((a+_a a~_b)^(k1 s1) (a+_c a~_d)^(k2 s2))^(kappa k) (written order a+_a a+_c a~_d a~_b), from the cut tables and the
    chains of sections 6 and 19.1 (tree overlaps of tools/lstrees.py, 9j step factors of section 4), against the operator
    on the determinants of the whole shells between the CSFs (made on the determinants): p d, s p f, p f, p g, s p p d.
 3. The elements between the states |(LS)JM> of section 26, item 4 (K = 0: kappa k = 11, 22; K = 1: 10, 01, 21; J' != J
    included) from those reduced elements, against the operator on the determinants.
 4. Spectrum: p d with three electrons, p and d cut at two: a random real combination of scalars (kappa k = 11 and 22,
    one- and two-electron), made symmetric; the blocks of J from the cut tables, each eigenvalue 2J + 1 times, are the
    spectrum of the operator on the determinants with n_p, n_d <= 2 (the CI space restricted by configuration).
Controls (must fail): one sign of a+ in the cut table (2); the sign (-1)^(L - S - L' + S') in the J form (3); a product of
two operators is not the product of their submatrices, P O O P != P O P O P for O moving an electron between p and d (4).
Usage: python3 checks/check_cut_rank.py (numpy for part 4; about 1 min)
"""
import functools
import itertools
import json
import math
import os
import random
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import lsn  # noqa: E402
import lstrees as T  # noqa: E402
from gen_shellops_j import cg as cgR  # noqa: E402

FAIL = []
PAT = json.load(open(os.path.join(ROOT, "tables", "lf", "chain_patterns.json"), encoding="utf8"))
CASES = {tuple(c["pattern"]): c for k in ("two_electron", "one_electron") for c in PAT[k]}


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def fl(x):
    return math.copysign(math.sqrt(abs(x)), x)


@functools.lru_cache(None)
def cg(a, ma, b, mb, c, mc):
    """<a ma b mb|c mc>, doubled"""
    if ma + mb != mc or abs(mc) > c or abs(ma) > a or abs(mb) > b or not T.tri(a, b, c):
        return 0.0
    return cgR(a, b, (a + b - c) // 2, (a - ma) // 2, (b - mb) // 2, (c - mc) // 2)


def shape(x):
    return x if isinstance(x, int) else (shape(x[0]), shape(x[1]))


for _c in CASES.values():
    _c["tshape"] = shape(_c["shape"])


# ---------------------------------------------------------------- 1. cut against whole, exactly
def products(l, C, A):
    """{(kind, ranks...): elements} for every product of section 2"""
    e = 2 * l
    o = (1, e)
    R2 = [(s, L) for s in (0, 2) for L in range(0, 2 * e + 1, 2)]
    out = {}
    for k in R2:
        out["CA", k] = lsn.product(o, o, k, C, A, -1)
        out["CC", k] = lsn.product(o, o, k, C, C, 1)
        out["AA", k] = lsn.product(o, o, k, A, A, -1)
    cc = [k for k in R2 if out["CC", k]]
    aa = [k for k in R2 if out["AA", k]]

    def up(x, y):
        return [(s, L) for s in range(abs(x[0] - y[0]), x[0] + y[0] + 1, 2) for L in range(abs(x[1] - y[1]), x[1] + y[1] + 1, 2)]
    for k1 in cc:
        for k in up(k1, o):
            out["CCA", k1, k] = lsn.product(k1, o, k, out["CC", k1], A, -1)
        for k2 in aa:
            for k in up(k1, k2):
                out["CCAA", k1, k2, k] = lsn.product(k1, k2, k, out["CC", k1], out["AA", k2], -2)
    for k2 in aa:
        for k in up(o, k2):
            out["CAA", k2, k] = lsn.product(o, k2, k, C, out["AA", k2], -2)
    return out


DN = {"CA": 0, "CC": 2, "AA": -2, "CCA": 1, "CAA": -1, "CCAA": 0}


def part1():
    print("1. cut against whole, exactly")
    for l in (1, 2):
        _, R = lsn.shell(l, 4)
        whole = products(l, lsn.creation(R), lsn.annihilation(l, R))
        Rc = {k: v for k, v in R.items() if k[0] <= 2}
        cut = products(l, lsn.creation(Rc), lsn.annihilation(l, Rc))
        n = bad = 0
        for key, P in whole.items():
            w = {q: v for q, v in P.items() if q[0] <= 2 and q[0] + DN[key[0]] <= 2}
            c = cut.get(key, {})
            n += len(set(w) | set(c))
            bad += sum(w.get(q) != c.get(q) for q in set(w) | set(c))
        ok(f"{'spd'[l]}: {len(whole)} operators, {n} elements with n <= 2, {bad} differ", n > 0 and bad == 0)


# ---------------------------------------------------------------- the cut shells
class Cut:
    """the shell l cut at two electrons; elements of the products made when asked for"""

    def __init__(self, l, control=False):
        self.l, self.o = l, (1, 2 * l)
        C, A = lsn.closed(l)
        if control:                                      # one element of a+ with the wrong sign
            C = dict(C)
            k = next(k for k in C if k[0] == 1 and k[1][1:3] == (2, 2))
            C[k] = -C[k]
        self.memo = {"C": C, "A": A}
        self.states = [(0, 0, 0), (1, 1, 2 * l)] + [(2, 2 * (L % 2), 2 * L) for L in range(2 * l + 1)]

    def op(self, kind, k, *inner):
        if kind in ("C", "A"):
            return self.memo[kind]
        key = (kind, k) + inner
        if key not in self.memo:
            o, C, A = self.o, self.memo["C"], self.memo["A"]
            self.memo[key] = {
                "CA": lambda: lsn.product(o, o, k, C, A, -1),
                "CC": lambda: lsn.product(o, o, k, C, C, 1),
                "AA": lambda: lsn.product(o, o, k, A, A, -1),
                "CCA": lambda: lsn.product(inner[0], o, k, self.op("CC", inner[0]), A, -1),
                "CAA": lambda: lsn.product(o, inner[0], k, C, self.op("AA", inner[0]), -2),
                "CCAA": lambda: lsn.product(inner[0], inner[1], k, self.op("CC", inner[0]), self.op("AA", inner[1]), -2),
            }[kind]()
        return self.memo[key]

    def el(self, kind, k, inner, g, f):
        def v(t):
            return (0 if t[0] < 1 else 1 if t[0] == 1 else 0 if t[2] == 0 else 2,) + t[1:] + (1,)
        return fl(self.op(kind, k, *inner).get((f[0], v(g), v(f)), 0))


def N9(h, th1, f, P1, th, P, g, Ps1, Ps):
    """the step factor of section 4, item 2, for one angular momentum (doubled labels)"""
    return math.sqrt((th + 1) * (P + 1) * (g + 1) * (Ps1 + 1)) * T.nine(h, th1, th, f, P1, P, g, Ps1, Ps)


def chains(case, sl, ss, lf):
    """[(eps w_L w_S, [(shell rank from the lowest, kind, (2k_S, 2k_L), inner, theta, number of operators)])]"""
    one = [1] * len(lf)
    Ls = [(t, T.overlap(t, sl, lf)) for t in T.labelings(case["tshape"], lf, T.lab(sl, lf))]
    Ss = [(t, T.overlap(t, ss, one)) for t in T.labelings(case["tshape"], one, T.lab(ss, one))]
    out = []
    for (tl, wl), (ts, ws) in itertools.product(Ls, Ss):
        if abs(wl * ws) < 1e-13:
            continue
        nl, ns, res = tl, ts, []
        for i, (rank, kind, pos) in enumerate(case["groups"]):
            last = i == len(case["groups"]) - 1
            hl, hs = (nl, ns) if last else (nl[0], ns[0])
            th = (T.lab(ns, one), T.lab(nl, lf))
            k = (T.lab(hs, one), T.lab(hl, lf))
            inn = {"CCA": [0], "CAA": [1], "CCAA": [0, 1]}.get(kind, [])
            res.append((rank, kind, k, tuple((hs[j][2], hl[j][2]) for j in inn), th, len(pos)))
            if not last:
                nl, ns = nl[1], ns[1]
        out.append((case["eps"] * wl * ws, res[::-1]))
    return out


def chain_el(shells, ch, bra, ket):
    """the product of the step factors of section 4 along the chain; bra, ket = [(state, (2S_k, 2L_k))] from the lowest"""
    touched = {r: x for r, *x in ch}
    th1, P1, Ps1 = (0, 0), (0, 0), (0, 0)
    par, val = 0, 1.0
    for a, sh in enumerate(shells):
        (g, Ps), (f, P) = bra[a], ket[a]
        if a in touched:
            kind, k, inner, th, nop = touched[a]
            r = sh.el(kind, k, inner, g, f)
        else:
            k, th, nop = (0, 0), th1, 0
            r = float(g == f)
        val *= r
        if not val:
            return 0.0
        val *= (-1) ** (par * f[0])
        if a == 0:
            val *= th == k
        else:
            val *= math.prod(N9(k[i], th1[i], f[i + 1], P1[i], th[i], P[i], g[i + 1], Ps1[i], Ps[i]) for i in (0, 1))
        th1, P1, Ps1 = th, P, Ps
        par = (par + nop) % 2
    return val


def csfs(shells, nel):
    out = [[]]
    for sh in shells:
        new = []
        for c in out:
            for st in sh.states:
                if sum(x[0][0] for x in c) + st[0] > nel:
                    continue
                S0, L0 = c[-1][1] if c else (0, 0)
                new += [c + [(st, (S, L))] for S in range(abs(st[1] - S0), st[1] + S0 + 1, 2)
                        for L in range(abs(st[2] - L0), st[2] + L0 + 1, 2)]
        out = new
    return [c for c in out if sum(x[0][0] for x in c) == nel]


def reduced(shells, chs, bra, ket):
    return sum(w * chain_el(shells, ch, bra, ket) for w, ch in chs)


# ---------------------------------------------------------------- determinants of the whole shells (|l m> x spin)
class Dets:
    def __init__(self, ls):
        self.ls = ls
        self.bit = {}
        for a, l in enumerate(ls):
            for m in range(-2 * l, 2 * l + 1, 2):
                for s in (1, -1):
                    self.bit[a, m, s] = len(self.bit)
        self.memo = {}

    @staticmethod
    def one(op, u, d):
        """a+_u (op True) or a_u on the determinant d: (d', sign) or None"""
        if op == (d >> u & 1):
            return None
        return d ^ (1 << u), (-1) ** (d & ((1 << u) - 1)).bit_count()

    def apply(self, word, v):
        """word = [(create?, u)] in the written order, applied to {det: value}"""
        out = {}
        for d, x in v.items():
            for op, u in reversed(word[1]):
                r = self.one(op, u, d)
                if r is None:
                    break
                d, sg = r
                x = x * sg
            else:
                out[d] = out.get(d, 0) + word[0] * x
        return out

    def elem(self, kind, a, m, s):
        """a+ or a~ of the shell a, component (m, s), as (coefficient, (create?, u))"""
        l = 2 * self.ls[a]
        if kind == "C":
            return 1, (True, self.bit[a, m, s])
        return (-1) ** ((l - m + 1 - s) // 2), (False, self.bit[a, -m, -s])

    def words(self, pos, kinds, sl, ss, q, mu):
        """the component (q, mu) of the operators of the positions in the written order, coupled by the source trees,
        as a list of words (coefficient, [(create?, u)])"""
        key = (tuple(pos), kinds, sl, ss, q, mu)
        if key in self.memo:
            return self.memo[key]
        leaf = [2 * self.ls[a] for a in pos]
        n = len(pos)

        def amp(t, m, j):
            if isinstance(t, int):
                return j[t], m[t], 1.0
            a, ma, x = amp(t[0], m, j)
            b, mb, y = amp(t[1], m, j)
            return t[2], ma + mb, (x * y * cg(a, ma, b, mb, t[2], ma + mb) if x and y else 0.0)
        S = [(ms, amp(ss, ms, [1] * n)) for ms in itertools.product((1, -1), repeat=n)]
        S = [(ms, x[2]) for ms, x in S if x[1] == mu and x[2]]
        out = []
        for m in itertools.product(*[range(-j, j + 1, 2) for j in leaf]):
            if sum(m) != q:
                continue
            x = amp(sl, m, leaf)[2]
            if not x:
                continue
            for ms, y in S:
                c, w = x * y, []
                for i in range(n):
                    g, e = self.elem(kinds[i], pos[i], m[i], ms[i])
                    c *= g
                    w.append(e)
                out.append((c, w))
        self.memo[key] = out
        return out

    def tensor(self, pos, kinds, sl, ss, q, mu, v):
        out = {}
        for w in self.words(pos, kinds, sl, ss, q, mu):
            for d, x in self.apply(w, v).items():
                out[d] = out.get(d, 0) + x
        return out

    def shellop(self, a, st, ml, ms, v):
        """the state st of the shell a as a creation operator, component (ml, ms)"""
        if st[0] == 0:
            return v
        if st[0] == 1:
            return self.apply((1, [(True, self.bit[a, ml, ms])]), v)
        l = 2 * self.ls[a]
        out = {}
        for m1 in range(-l, l + 1, 2):
            for s1 in (1, -1):
                x = cg(l, m1, l, ml - m1, st[2], ml) * cg(1, s1, 1, ms - s1, st[1], ms) / math.sqrt(2)
                if x:
                    w = (x, [(True, self.bit[a, m1, s1]), (True, self.bit[a, ml - m1, ms - s1])])
                    for d, y in self.apply(w, v).items():
                        out[d] = out.get(d, 0) + y
        return out

    def csf(self, c, ML, MS):
        key = (tuple(c), ML, MS)
        if key in self.memo:
            return self.memo[key]
        if not c:
            return {0: 1.0} if ML == MS == 0 else {}
        (st, (S, L)), rest = c[-1], c[:-1]
        S0, L0 = rest[-1][1] if rest else (0, 0)
        out = {}
        if abs(ML) <= L and abs(MS) <= S:
            for m in range(-st[2], st[2] + 1, 2):
                for s in range(-st[1], st[1] + 1, 2):
                    x = cg(st[2], m, L0, ML - m, L, ML) * cg(st[1], s, S0, MS - s, S, MS)
                    if x:
                        for d, y in self.shellop(len(c) - 1, st, m, s, self.csf(rest, ML - m, MS - s)).items():
                            out[d] = out.get(d, 0) + x * y
        self.memo[key] = out
        return out

    def jstate(self, c, J, M):
        S, L = c[-1][1]
        out = {}
        for m in range(-L, L + 1, 2):
            x = cg(L, m, S, M - m, J, M)
            if x:
                for d, y in self.csf(c, m, M - m).items():
                    out[d] = out.get(d, 0) + x * y
        return out


def dot(a, b):
    return sum(x * b.get(d, 0) for d, x in a.items())


# ---------------------------------------------------------------- random operators
def operator(rng, nshell, ls, ranks):
    """a random tensor operator: (positions, kinds, space tree, spin tree, case, dn) of rank ranks = (2kappa, 2k)"""
    rk, rs = ranks
    while True:
        two = rng.random() < .8
        pos = [rng.randrange(nshell) for _ in range(4 if two else 2)]
        lf = [2 * ls[a] for a in pos]

        def R(a, b):
            return rng.choice(range(abs(a - b), a + b + 1, 2))
        if two:
            K1, K2 = R(lf[0], lf[3]), R(lf[1], lf[2])
            k1, k2 = R(1, 1), R(1, 1)
            if not (T.tri(K1, K2, rk) and T.tri(k1, k2, rs)):
                continue
            sl, ss, pat = ((0, 3, K1), (1, 2, K2), rk), ((0, 3, k1), (1, 2, k2), rs), (pos[0], pos[3], pos[1], pos[2])
            kinds = "CCAA"
        else:
            if not (T.tri(lf[0], lf[1], rk) and T.tri(1, 1, rs)):
                continue
            sl, ss, pat, kinds = (0, 1, rk), (0, 1, rs), tuple(pos), "CA"
        rank = sorted(set(pos))
        case = CASES[tuple(rank.index(a) for a in pat)]
        dn = {a: sum((x == "C") - (x == "A") for x, b in zip(kinds, pos) if b == a) for a in range(nshell)}
        chs = [(w, [(rank[r],) + tuple(x) for r, *x in ch]) for w, ch in chains(case, sl, ss, lf)]
        return pos, kinds, sl, ss, chs, dn


# ---------------------------------------------------------------- 2. reduced elements
def part2_case(ls, nel, nop, rng, control=False):
    D, SH = Dets(ls), [Cut(l, control) for l in ls]
    CS = csfs(SH, nel)
    worst = cnt = n = nz = 0
    while cnt < nop:
        ranks = (rng.choice((0, 2, 4)), rng.choice((0, 2, 4)))
        pos, kinds, sl, ss, chs, dn = operator(rng, len(ls), ls, ranks)
        rk, rs = ranks
        kets = [c for c in CS if all(0 <= c[a][0][0] + dn[a] <= 2 for a in dn)]
        if not kets:
            continue
        ket = rng.choice(kets)
        S1, L1 = ket[-1][1]
        bras = [c for c in CS if all(c[a][0][0] == ket[a][0][0] + dn[a] for a in dn)
                and T.tri(rs, S1, c[-1][1][0]) and T.tri(rk, L1, c[-1][1][1])]
        if not bras:
            continue
        S, L = rng.choice(bras)[-1][1]
        M1 = max(range(-L1, L1 + 1, 2), key=lambda m: abs(cg(rk, L - m, L1, m, L, L)))
        s1 = max(range(-S1, S1 + 1, 2), key=lambda m: abs(cg(rs, S - m, S1, m, S, S)))
        c0 = cg(rk, L - M1, L1, M1, L, L) * cg(rs, S - s1, S1, s1, S, S)
        v = D.tensor(pos, kinds, sl, ss, L - M1, S - s1, D.csf(ket, M1, s1))
        for b in [c for c in bras if c[-1][1] == (S, L)]:
            d = dot(v, D.csf(b, L, S)) / c0
            e = reduced(SH, chs, b, ket)
            worst = max(worst, abs(d - e))
            n += 1
            nz += abs(d) > 1e-9
        cnt += 1
    return cnt, n, nz, worst, len(CS)


def part2(rng):
    print("2. reduced elements from the cut tables against the determinants")
    for ls, nel, nop in (([1, 2], 2, 120), ([1, 2], 3, 120), ([0, 1, 3], 3, 100), ([1, 3], 4, 50), ([1, 4], 3, 40),
                         ([0, 1, 1, 2], 4, 40)):
        cnt, n, nz, w, ncsf = part2_case(ls, nel, nop, rng)
        ok(f"l = {ls}, {nel} electrons, {ncsf} CSFs: {cnt} operators, {n} elements ({nz} not zero), error {w:.1e}",
           w < 1e-12 and nz > 0)
    cnt, n, nz, w, _ = part2_case([1, 2], 3, 120, rng, control=True)
    ok(f"control: one sign of a+ changed, {n} elements, error {w:.2f} (must be > 0.1)", w > 0.1)


# ---------------------------------------------------------------- 3. the states of J
def jform(rk, rs, K, Q, b, J, M, ket, J1, M1, R, wrong=False):
    S, L = b[-1][1]
    S1, L1 = ket[-1][1]
    e = cg(K, Q, J1, M1, J, M) * math.sqrt((L + 1) * (S + 1) * (K + 1) * (J1 + 1)) * T.nine(rk, rs, K, L1, S1, J1, L, S, J)
    if wrong:
        e *= (-1) ** ((L - S - L1 + S1) // 2)
    return e * R


def coupled(D, pos, kinds, sl, ss, rk, rs, K, Q, v):
    """[O^(kappa k)]^K_Q on v"""
    out = {}
    for q in range(-rk, rk + 1, 2):
        c = cg(rk, q, rs, Q - q, K, Q)
        if c:
            for d, x in D.tensor(pos, kinds, sl, ss, q, Q - q, v).items():
                out[d] = out.get(d, 0) + c * x
    return out


def part3_case(ls, nel, nop, rng, wrong=False):
    D, SH = Dets(ls), [Cut(l) for l in ls]
    CS = csfs(SH, nel)
    worst = n = nz = off = cnt = 0
    while cnt < nop:
        rk, rs, K = rng.choice([(2, 2, 0), (4, 4, 0), (2, 0, 2), (0, 2, 2), (4, 2, 2)])
        pos, kinds, sl, ss, chs, dn = operator(rng, len(ls), ls, (rk, rs))
        ket = rng.choice(CS)
        S1, L1 = ket[-1][1]
        J1 = rng.choice(range(abs(L1 - S1), L1 + S1 + 1, 2))
        M1 = rng.choice(range(-J1, J1 + 1, 2))
        bras = [c for c in CS if all(c[a][0][0] == ket[a][0][0] + dn[a] for a in dn)]
        if not bras:
            continue
        Q = rng.choice(range(-K, K + 1, 2))
        v = coupled(D, pos, kinds, sl, ss, rk, rs, K, Q, D.jstate(ket, J1, M1))
        for b in rng.sample(bras, min(8, len(bras))):
            S, L = b[-1][1]
            R = None
            for J in range(abs(L - S), L + S + 1, 2):
                M = Q + M1
                if abs(M) > J:
                    continue
                if R is None:
                    R = reduced(SH, chs, b, ket)
                e = jform(rk, rs, K, Q, b, J, M, ket, J1, M1, R, wrong)
                d = dot(v, D.jstate(b, J, M))
                worst = max(worst, abs(d - e))
                n += 1
                nz += abs(d) > 1e-9
                off += J != J1 and abs(d) > 1e-9
        cnt += 1
    return cnt, n, nz, off, worst


def part3(rng):
    print("3. the states of J")
    for ls, nel, nop in (([1, 2], 3, 120), ([0, 1, 3], 3, 80), ([1, 3], 4, 40)):
        cnt, n, nz, off, w = part3_case(ls, nel, nop, rng)
        ok(f"l = {ls}, {nel} electrons: {cnt} operators, {n} elements ({nz} not zero, {off} with J' != J), error {w:.1e}",
           w < 1e-12 and off > 0)
    cnt, n, nz, off, w = part3_case([1, 2], 3, 80, rng, wrong=True)
    ok(f"control: (-1)^(L - S - L' + S') in the J form, error {w:.2f} (must be > 0.1)", w > 0.1)


# ---------------------------------------------------------------- 4. the spectrum
def part4(rng):
    print("4. spectrum of a scalar on p d, three electrons, p and d cut at two")
    ls, nel = [1, 2], 3
    D, SH = Dets(ls), [Cut(l) for l in ls]
    CS = csfs(SH, nel)
    occ = [sum(1 << D.bit[0, m, s] for m in range(-2, 3, 2) for s in (1, -1)),
           sum(1 << D.bit[1, m, s] for m in range(-4, 5, 2) for s in (1, -1))]
    alld = [sum(1 << u for u in c) for c in itertools.combinations(range(len(D.bit)), nel)]
    kept = [d for d in alld if all((d & o).bit_count() <= 2 for o in occ)]
    terms = []
    while len(terms) < 8:
        rk = rs = rng.choice((2, 4))
        terms.append((rng.uniform(-1, 1), rk, rs) + operator(rng, 2, ls, (rk, rs)))

    def detmat(basis, sel):
        ix = {d: i for i, d in enumerate(basis)}
        out = []
        for c, rk, rs, pos, kinds, sl, ss, chs, dn in sel:
            M = np.zeros((len(basis), len(basis)))
            for j, d in enumerate(basis):
                for e, x in coupled(D, pos, kinds, sl, ss, rk, rs, 0, 0, {d: 1.0}).items():
                    if e in ix:
                        M[ix[e], j] += c * x
            out.append(M)
        return out
    Mk = sum(detmat(kept, terms))
    Mk = (Mk + Mk.T) / 2
    ev = []
    for J in range(0, 12):
        rows = [c for c in CS if abs(c[-1][1][1] - c[-1][1][0]) <= J <= sum(c[-1][1]) and (sum(c[-1][1]) - J) % 2 == 0]
        if not rows:
            continue
        B = np.zeros((len(rows), len(rows)))
        for i, b in enumerate(rows):
            for j, k in enumerate(rows):
                for c, rk, rs, pos, kinds, sl, ss, chs, dn in terms:
                    if all(b[a][0][0] == k[a][0][0] + dn[a] for a in dn):
                        B[i, j] += c * jform(rk, rs, 0, 0, b, J, J, k, J, J, reduced(SH, chs, b, k))
        B = (B + B.T) / 2
        ev += list(np.linalg.eigvalsh(B)) * (J + 1)
    ev, ed = np.sort(ev), np.linalg.eigvalsh(Mk)
    ok(f"{len(kept)} determinants, {len(CS)} CSFs: the blocks of J give the spectrum, error "
       f"{abs(ev - ed).max() if len(ev) == len(ed) else float('nan'):.1e} (largest eigenvalue {abs(ed).max():.2f})",
       len(ev) == len(ed) and abs(ev - ed).max() < 1e-10 and abs(ed).max() > 0.1)
    # O moves one electron between p and d: p d^2 -> d^3 (outside the cut) -> p d^2
    hop = [(1.0, 2, 2, pos, "CA", (0, 1, 2), (0, 1, 2), None, None) for pos in ([1, 0], [0, 1])]
    O = sum(detmat(alld, hop))
    ix = [alld.index(d) for d in kept]
    sub = np.ix_(ix, ix)
    d = abs((O @ O)[sub] - O[sub] @ O[sub]).max()
    ok(f"control: P O O P - P O P O P = {d:.2f} (must be > 0.01; {len(alld)} determinants without the cut)", d > 0.01)


def main():
    t0 = time.time()
    rng = random.Random(40)
    part1()
    part2(rng)
    part3(rng)
    part4(rng)
    print(f"{time.time() - t0:.0f} s")
    print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
