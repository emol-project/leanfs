#!/usr/bin/env python3
"""Quasi-spin factors of a+ in the shells j^n, j half-integer (relativistic stage, step 4a; `JShellQS`).

LeanFS proves (`Su2Corep.jcre_same`, `jcre_down`) that in seniority conventions of j^n (N = 2j + 1 orbitals,
n = v + 2k electrons of seniority v) the reduced elements of a+ depend on n only through the quasi-spin factors

  (v, k) -> (v + 1, k)  :  sqrt((N - 2v - 2k)/(N - 2v))  times  v -> v + 1,
  (v + 1, k) -> (v, k + 1)  :  sqrt(k + 1)  times  (v + 1, 0) -> (v, 1),

for 2(v + 1 + 2k) <= N and 2(v + 2(k + 1)) <= N. This script checks, independently of Lean:

1. in the m-scheme (Fock space of the N orbitals, determinants), j = 3/2 .. 9/2: the primitive spaces P_v (states of
   v electrons killed by the pair annihilator), the normalized multiplets f_k(p) = L^k p / |L^k p|, and both factors
   as identities of matrix elements <f_k(p')| a+_mu |f_k(p)> for random p, p' and every orbital mu (the identity of
   reduced elements holds element by element). Controls: the factor 1 in place of the quasi-spin factor (k >= 1).
2. the certified tables tables/lf/cfp_j3_2.json, cfp_j5_2.json, cfp_j7_2.json (reduced elements
   <j^n x||a+||j^(n-1) x0>, labels [v, 2J], signed squares exact): the squares of the reduced elements obey both
   factors exactly (rational arithmetic); the signs are reported. Below half filling only, as in the theorems.
"""
import json
import math
import os
import random
from fractions import Fraction

import numpy as np

random.seed(4)
rng = np.random.default_rng(4)
FAIL = []
CONTROL = []


def ok(msg, cond):
    print(('ok   ' if cond else 'FAIL ') + msg)
    if not cond:
        FAIL.append(msg)


# ---------- the m-scheme ----------

def popcount(x):
    return bin(x).count('1')


class Shell:
    """Orbitals i = 0 .. N-1 with m = j - i (twice: m2 = tj - 2i); determinants are bit masks."""

    def __init__(self, tj):
        self.tj = tj
        self.N = tj + 1
        self.dim = 1 << self.N
        self.cre = [self._cre(i) for i in range(self.N)]
        # the pair J = 0: A+ = sum_m (-1)^(j - m) a+_m a+_(-m)
        P = np.zeros((self.dim, self.dim))
        for i in range(self.N):
            ibar = self.N - 1 - i
            P += (-1) ** i * self.cre[i] @ self.cre[ibar]
        self.L = P
        self.Lam = P.T

    def _cre(self, i):
        M = np.zeros((self.dim, self.dim))
        for s in range(self.dim):
            if not s >> i & 1:
                M[s | 1 << i, s] = (-1) ** popcount(s & ((1 << i) - 1))
        return M

    def sector(self, n):
        return [s for s in range(self.dim) if popcount(s) == n]

    def prim(self, v):
        """An orthonormal basis (columns, full Fock vectors) of P_v."""
        idx = self.sector(v)
        if not idx:
            return np.zeros((self.dim, 0))
        A = self.Lam[:, idx]
        _, sv, vt = np.linalg.svd(A)
        rank = int(np.sum(sv > 1e-9))
        ker = vt[rank:].T
        B = np.zeros((self.dim, ker.shape[1]))
        B[idx, :] = ker
        return B

    def Lk(self, k):
        return np.linalg.matrix_power(self.L, k)


def rand_in(B):
    c = rng.standard_normal(B.shape[1])
    x = B @ c
    return x / np.linalg.norm(x)


def fk(S, Lk, p, norm):
    return (Lk @ p) / norm


def run_mscheme():
    print('== 1. m-scheme: the quasi-spin factors of a+ ==')
    total = 0
    worst = 0.0
    for tj in (3, 5, 7, 9):
        S = Shell(tj)
        N = S.N
        Pv = {v: S.prim(v) for v in range(0, N // 2 + 1)}
        for v in range(0, N // 2 + 1):
            if Pv[v].shape[1] == 0:
                continue
            # dim P_v = C(N, v) - C(N, v - 2)
            want = math.comb(N, v) - (math.comb(N, v - 2) if v >= 2 else 0)
            ok(f'j={tj}/2 dim P_{v} = {want}', Pv[v].shape[1] == want)
        for v in range(0, N // 2):
            for k in range(0, N):
                if 2 * (v + 1 + 2 * k) > N or Pv[v].shape[1] == 0 or Pv[v + 1].shape[1] == 0:
                    continue
                Lk = S.Lk(k)
                cv = np.linalg.norm(Lk @ Pv[v][:, 0])
                cv1 = np.linalg.norm(Lk @ Pv[v + 1][:, 0])
                fac = math.sqrt((N - 2 * v - 2 * k) / (N - 2 * v))
                err = 0.0
                cerr = 0.0
                for _ in range(4):
                    p = rand_in(Pv[v])
                    q = rand_in(Pv[v + 1])
                    for mu in range(N):
                        lhs = fk(S, Lk, q, cv1) @ S.cre[mu] @ fk(S, Lk, p, cv)
                        rhs0 = q @ S.cre[mu] @ p
                        err = max(err, abs(lhs - fac * rhs0))
                        cerr = max(cerr, abs(lhs - rhs0))
                        total += 1
                worst = max(worst, err)
                ok(f'j={tj}/2 same (v={v}, k={k}) factor sqrt({N - 2 * v - 2 * k}/{N - 2 * v}): diff {err:.1e}',
                   err < 1e-10)
                if k >= 1:
                    CONTROL.append(cerr > 1e-3)
        for v in range(0, N // 2):
            for k in range(0, N):
                if 2 * (v + 2 * (k + 1)) > N or Pv[v].shape[1] == 0 or Pv[v + 1].shape[1] == 0:
                    continue
                Lk, Lk1, L1 = S.Lk(k), S.Lk(k + 1), S.Lk(1)
                cp = np.linalg.norm(Lk @ Pv[v + 1][:, 0])
                cq = np.linalg.norm(Lk1 @ Pv[v][:, 0])
                cq1 = np.linalg.norm(L1 @ Pv[v][:, 0])
                fac = math.sqrt(k + 1)
                err = 0.0
                cerr = 0.0
                for _ in range(4):
                    p = rand_in(Pv[v + 1])
                    q = rand_in(Pv[v])
                    for mu in range(N):
                        lhs = fk(S, Lk1, q, cq) @ S.cre[mu] @ fk(S, Lk, p, cp)
                        rhs0 = fk(S, L1, q, cq1) @ S.cre[mu] @ p
                        err = max(err, abs(lhs - fac * rhs0))
                        cerr = max(cerr, abs(lhs - rhs0))
                        total += 1
                worst = max(worst, err)
                ok(f'j={tj}/2 down (v={v}, k={k}) factor sqrt({k + 1}): diff {err:.1e}', err < 1e-10)
                if k >= 1:
                    CONTROL.append(cerr > 1e-3)
    print(f'   {total} matrix elements, max diff {worst:.1e}')


# ---------- the certified tables ----------

def ssq(s):
    """The signed square 'a/b' or 'a' as a Fraction."""
    return Fraction(s)


def run_tables():
    print('== 2. certified tables cfp_j*.json ==')
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(here)
    nsame = ndown = 0
    signs = {}
    for name, tj in (('cfp_j3_2.json', 3), ('cfp_j5_2.json', 5), ('cfp_j7_2.json', 7)):
        d = json.load(open(os.path.join(root, 'tables', 'lf', name), encoding='utf-8'))
        N = tj + 1
        red = {}
        for r in d['cfp']:
            red[(r['n'], tuple(r['child']), tuple(r['parent']))] = ssq(r['value_ssq'])
        for (n, child, parent), q in red.items():
            vc, vp = child[0], parent[0]
            if vc == vp + 1:
                v = vp
                k2 = n - 1 - v
                if k2 % 2 or 2 * n > N:
                    continue
                k = k2 // 2
                if k == 0:
                    continue
                base = red.get((v + 1, child, parent))
                fac = Fraction(N - 2 * v - 2 * k, N - 2 * v)
                good = base is not None and abs(q) == fac * abs(base)
                ok(f'j={tj}/2 n={n} {child}<-{parent} same: r^2 = {abs(q)} = {fac} * {abs(base)}', good)
                signs.setdefault((tj, 'same'), []).append((q > 0) == (base > 0))
                nsame += 1
            elif vc + 1 == vp:
                v = vc
                k1 = n - v
                if k1 % 2 or 2 * n > N:
                    continue
                k = k1 // 2 - 1
                if k == 0:
                    continue
                base = red.get((v + 2, child, parent))
                fac = Fraction(k + 1)
                good = base is not None and abs(q) == fac * abs(base)
                ok(f'j={tj}/2 n={n} {child}<-{parent} down: r^2 = {abs(q)} = {fac} * {abs(base)}', good)
                signs.setdefault((tj, 'down'), []).append((q > 0) == (base > 0))
                ndown += 1
    print(f'   {nsame} identities "same", {ndown} identities "down" (k >= 1)')
    for key, lst in sorted(signs.items()):
        print(f'   sign of the table equal to that of k = 0, j={key[0]}/2 {key[1]}: {sum(lst)} of {len(lst)}')


if __name__ == '__main__':
    run_mscheme()
    run_tables()
    print(f'controls (factor 1 in place of the quasi-spin factor, k >= 1): {sum(CONTROL)} of {len(CONTROL)} detected')
    if not all(CONTROL):
        FAIL.append('control not detected')
    print(f'FAILURES {len(FAIL)}')
    raise SystemExit(1 if FAIL else 0)
