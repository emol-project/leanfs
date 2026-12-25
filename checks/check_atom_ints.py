#!/usr/bin/env python3
"""The reduced two-electron integrals of an atom from the radial integrals (docs/SHELL_ENGINE.md, section 24, item 4;
hexpr R36, item 4; LeanFS/AtomInts.lean).

Orbitals phi_(a i) = P_a(r)/r r_(l_a, i)(Omega), r the real harmonics of check_realbasis.py (order 0, 1c, 1s, ...).
1/r12 = sum_k (4 pi/(2k+1)) (r<^k / r>^(k+1)) P-addition: sum_mu r_kmu(1) r_kmu(2) = (2k+1)/(4 pi) P_k(cos gamma12).
For each k separately (R^k(ab; cd) = 1, the others 0) the angular part of (a_i b_j|c_k d_l) is
   I_k(ij, kl) = int int r_a(1) r_b(1) P_k(cos gamma12) r_c(2) r_d(2) dOmega1 dOmega2,
computed here by quadrature on two spheres with the Cartesian harmonics: no Clebsch-Gordan coefficient and no U.
1. X^kappa of section 5 (with the couplings B^t of the real basis, tools/gen_lsp.Bt) is
     X^k(ab; cd) = phi_ab phi_cd e^k(la, lb) e^k(lc, ld) for kappa = k, and 0 for kappa != k,
     e^k(l, l') = sqrt((2l+1)(2l'+1)) <l 0 l' 0|k 0> / (2k+1),  phi_ab = (-1)^((la mod 2)(lb mod 2)),
   for all la, lb, lc, ld <= 3; the example X^0(pp; ss) = +sqrt3 R^0.
2. The integrals are exactly sum_kappa X^kappa sum_q B B (no part outside the form of section 5).
3. e^k(l, l') = (-1)^l' <l||C^k||l'> / sqrt(2k+1), <l||C^k||l'> = (-1)^l sqrt((2l+1)(2l'+1)) (l k l'; 0 0 0) (Racah), and
   c^k(l m, l' m') = sqrt(4 pi/(2k+1)) int conj(Y_lm) Y_kq Y_l'm' = (-1)^(l-m) <l||C^k||l'> (l k l'; -m q m'), by quadrature with
   the complex harmonics; l, l' <= 4.
4. Textbook term energies of p^2 and d^2 from X^k (radial integrals F^k): the two-electron states of the real basis,
   sum_ij B^t[(ij), q] r_i(1) r_j(2), and the integrals rebuilt from X^k; coefficients of F^2/25 (p^2) and of F^2/441,
   F^4/441 (d^2). (phi enters squared here.)
Controls (must fail): without phi; with integrals of t = i^(l mod 2) r (one odd function in each pair).  Needs numpy.
"""
import itertools
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from check_realbasis import Y, cart, gauss_legendre, point  # noqa: E402
import gen_lsp  # noqa: E402

FAIL = []
LMAX = 3


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


XS, WS = gauss_legendre(14)
NPH = 30
GR, W = [], []
for x, w in zip(XS, WS):
    for j in range(NPH):
        GR.append(point(math.acos(x), 2 * math.pi * j / NPH))
        W.append(w * 2 * math.pi / NPH)
GR, W = np.array(GR), np.array(W)
F = {}
for l in range(LMAX + 1):
    raw = np.array([cart(l, *p) for p in GR]).T          # (2l+1, N)
    raw = raw / np.sqrt((raw ** 2 * W).sum(axis=1))[:, None]
    F[l] = raw
COS = GR @ GR.T
GQ = [(math.acos(x), 2 * math.pi * j / NPH, w * 2 * math.pi / NPH) for x, w in zip(XS, WS) for j in range(NPH)]


def legendre(k, x):
    p0, p1 = np.ones_like(x), x
    if k == 0:
        return p0
    for n in range(2, k + 1):
        p0, p1 = p1, ((2 * n - 1) * x * p1 - (n - 1) * p0) / n
    return p1


PK = {k: legendre(k, COS) for k in range(2 * LMAX + 1)}


def pair(la, lb, ph=(1, 1)):
    """the products r_a r_b on the grid, rows (i, j), with optional phases of the two functions"""
    return np.array([ph[0] * ph[1] * F[la][i] * F[lb][j] for i in range(2 * la + 1) for j in range(2 * lb + 1)]) * W


def cgz(l1, l2, k):
    return gen_lsp.cg(l1, 0, l2, 0, k, 0)


def e(l1, l2, k):
    return math.sqrt((2 * l1 + 1) * (2 * l2 + 1)) * cgz(l1, l2, k) / (2 * k + 1)


def phi(l1, l2):
    return -1 if l1 % 2 and l2 % 2 else 1


BT = {}


def Bt(x, y, z):
    if (x, y, z) not in BT:
        BT[x, y, z] = np.array(gen_lsp.Bt(x, y, z))
    return BT[x, y, z]


def threej(j1, j2, j3, m1, m2, m3):
    if m1 + m2 + m3:
        return 0.0
    return (-1) ** (j1 - j2 - m3) / math.sqrt(2 * j3 + 1) * gen_lsp.cg(j1, m1, j2, m2, j3, -m3)


def redC(l, k, l2):
    return (-1) ** l * math.sqrt((2 * l + 1) * (2 * l2 + 1)) * threej(l, k, l2, 0, 0, 0)


def terms(l, F):
    """the energies of the terms of l^2: {L: sum over pairs}, F = {k: F^k}"""
    X = {k: phi(l, l) ** 2 * e(l, l, k) ** 2 * F.get(k, 0.0) for k in range(0, 2 * l + 1, 2)}
    n = 2 * l + 1
    ints = np.zeros((n, n, n, n))           # (i k | j l) in chemists' notation, indices i, k, j, l
    for kap, x in X.items():
        B = Bt(l, l, kap)
        ints += x * np.einsum("pq,rq->pr", B, B).reshape(n, n, n, n)
    out = {}
    for L in range(2 * l + 1):
        B = Bt(l, l, L)[:, 0].reshape(n, n)  # one component of the term
        out[L] = float(np.einsum("ij,kl,ikjl->", B, B, ints))
    return out


def main():
    w1 = w2 = 0.0
    wphi = wt = 0.0
    nq = 0
    for la, lb, lc, ld in itertools.product(range(LMAX + 1), repeat=4):
        if (la + lb + lc + ld) % 2:
            continue
        Mab, Mcd = pair(la, lb), pair(lc, ld)
        for k in range(abs(la - lb), la + lb + 1):
            if not abs(lc - ld) <= k <= lc + ld:
                continue
            I = Mab @ PK[k] @ Mcd.T                       # (2k+1)/(4 pi) P_k times 4 pi/(2k+1)
            rec = np.zeros_like(I)
            for kap in range(max(abs(la - lb), abs(lc - ld)), min(la + lb, lc + ld) + 1):
                X = np.einsum("pq,rq,pr->", Bt(la, lb, kap), Bt(lc, ld, kap), I) / (2 * kap + 1)
                want = phi(la, lb) * phi(lc, ld) * e(la, lb, k) * e(lc, ld, k) if kap == k else 0.0
                w1 = max(w1, abs(X - want))
                if kap == k:
                    wphi = max(wphi, abs(X - e(la, lb, k) * e(lc, ld, k)))
                rec += X * Bt(la, lb, kap) @ Bt(lc, ld, kap).T
            w2 = max(w2, abs(I - rec).max())
            # integrals of t = i^(l mod 2) r, chemists' notation without conjugation
            pa = [1j if l % 2 else 1 for l in (la, lb, lc, ld)]
            It = (pair(la, lb, pa[:2]) @ PK[k] @ pair(lc, ld, pa[2:]).T)
            Xt = np.einsum("pq,rq,pr->", Bt(la, lb, k), Bt(lc, ld, k), It) / (2 * k + 1)
            wt = max(wt, abs(Xt - phi(la, lb) * phi(lc, ld) * e(la, lb, k) * e(lc, ld, k)))
            nq += 1
    ok(f"1. X^kappa = phi phi e e for kappa = k, 0 otherwise; {nq} cases (l <= {LMAX}, all k): {w1:.1e}", w1 < 1e-12)
    ok(f"2. the integrals are sum_kappa X^kappa B B: {w2:.1e}", w2 < 1e-12)
    ok(f"control: without the sign phi, error {wphi:.2f} (must be > 0.1)", wphi > 0.1)
    ok(f"control: integrals of t in place of r, error {wt:.2f} (must be > 0.1)", wt > 0.1)
    I = pair(1, 1) @ PK[0] @ pair(0, 0).T
    x0 = float(np.einsum("pq,rq,pr->", Bt(1, 1, 0), Bt(0, 0, 0), I))
    ok(f"1. the example X^0(pp; ss) = +sqrt3 R^0 (e^0(1, 1) = -sqrt3, phi = -1): {x0:+.12f}", abs(x0 - math.sqrt(3)) < 1e-12)
    # 3. e^k and c^k against the reduced elements of C^k
    w3 = w4 = 0.0
    for l1, l2 in itertools.product(range(5), repeat=2):
        for k in range(abs(l1 - l2), l1 + l2 + 1, 2):
            w3 = max(w3, abs(e(l1, l2, k) - (-1) ** l2 * redC(l1, k, l2) / math.sqrt(2 * k + 1)))
            if l1 <= 3 and l2 <= 3:
                for m1 in range(-l1, l1 + 1):
                    for m2 in range(-l2, l2 + 1):
                        q = m1 - m2
                        if abs(q) > k:
                            continue
                        num = math.sqrt(4 * math.pi / (2 * k + 1)) * sum(
                            wg * (Y(l1, m1, th, ph).conjugate() * Y(k, q, th, ph) * Y(l2, m2, th, ph))
                            for (th, ph, wg) in GQ)
                        want = (-1) ** (l1 - m1) * redC(l1, k, l2) * threej(l1, k, l2, -m1, q, m2)
                        w4 = max(w4, abs(num - want))
    ok(f"3. e^k = (-1)^l' <l||C^k||l'> / sqrt(2k+1), l, l' <= 4: {w3:.1e}", w3 < 1e-13)
    ok(f"3. c^k(l m, l' m') = (-1)^(l-m) <l||C^k||l'> (l k l'; -m q m'), quadrature, l, l' <= 3: {w4:.1e}", w4 < 1e-12)
    # 4. textbook p^2, d^2
    nm = "SPDFG"
    p2 = {L: 25 * terms(1, {2: 1.0})[L] for L in range(3)}
    want = {0: 10, 2: 1, 1: -5}
    ok("4. p^2, F^2/25: " + ", ".join(f"{nm[L]} {p2[L]:+.6f}" for L in (0, 2, 1)) + " (1S 10, 1D 1, 3P -5)",
       all(abs(p2[L] - v) < 1e-10 for L, v in want.items()) and abs(terms(1, {0: 1.0})[0] - 1) < 1e-12)
    d2 = {k: {L: 441 * terms(2, {k: 1.0})[L] for L in range(5)} for k in (2, 4)}
    want = {2: {0: 126, 1: 63, 2: -27, 3: -72, 4: 36}, 4: {0: 126, 1: -84, 2: 36, 3: -9, 4: 1}}
    for k in (2, 4):
        ok(f"4. d^2, F^{k}/441: " + ", ".join(f"{nm[L]} {d2[k][L]:+.6f}" for L in range(5)),
           all(abs(d2[k][L] - v) < 1e-9 for L, v in want[k].items()))
    print("all checks passed" if not FAIL else f"FAILURES {len(FAIL)}")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
