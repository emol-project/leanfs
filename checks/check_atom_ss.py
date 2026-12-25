#!/usr/bin/env python3
"""The spin-spin integrals of an atom (docs/SHELL_ENGINE.md section 26, item 5; hexpr R38, item 3 (c), step 3 of
notes/PLAN_rank_atoms_20261217_ja.md). numpy.

hexpr's kernel (R29): d_ab(r) = (delta_ab r^2 - 3 r_a r_b)/r^5, r = r_1 - r_2, as a distribution the principal value
with a small sphere around r = 0 (what the integration by parts of an integral program gives once the trace is dropped);
its Fourier transform is 4 pi (k_a k_b/k^2 - delta_ab/3). d^q = sum_ab T_(q, ab) d_ab (lfrank.CART2). The reduced
integrals x^(k1 k2)(ab|cd) are those of section 19.5 (d) with the couplings B^t, the orbitals P_a(r)/r r_(l_a)(Omega).

 1. Pointwise (r_1, r_2 fixed, r_1 != r_2; the angular integrals on two spheres, no expansion): the kernel reduces to
    (k1, k2) = (k, k + 2) for r_1 < r_2 and (k + 2, k) for r_1 > r_2 only, with
      x = -sqrt((2k + 5)!/(20 (2k)!)) E(k1; a, b) E(k2; c, d) r<^k / r>^(k + 3),
      E(kappa; a, b) = i^(p_a - p_kappa - p_b) sqrt([b]/[a]) <kappa 0 b 0|a 0>;
    all quartets l_a ... l_d <= 3, both orders of r_1, r_2.
 2. The contact term. For Gaussian radial functions the true reduced integrals (from the Fourier transform: Hankel
    transforms and the angular integrals over the direction of k, no expansion in r) equal the radial formula of 1,
    integrated over r_1 < r_2 and r_1 > r_2 (the shells), plus the reduction of
      c_ab(r_1, r_2) = 4 pi (n_a n_b - delta_ab/3) delta^3(r_1 - r_2),   n = r_1/|r_1|,
    that is d^q_contact = 4 pi sqrt(2/3) C^2_q(n) delta^3: the shells leave out exactly this term. Which (k1, k2) it
    reaches is printed.
 3. H_SS = sum_q sum_ab T_(q, ab) sum d^q(pq|rs) N[s_a(pq) s_b(rs)] on determinants (p p', p d, d, 2 and 3 electrons):
    the operator with the true integrals equals the one with the integrals of the shells (the radial formula without
    contact): the contact term vanishes as an operator (delta^3(r_12) and the spin rank 2 act on triplet pairs, whose
    spatial part is odd). The integrals themselves differ (the trap): printed, must be > 0.01.
Controls: the factor sqrt((2k+5)!/(20 (2k)!)) of k = 0 for every k (1 fails); the contact term with the opposite sign
(2 fails); the integrals of the shells with the sign of the part (k1, k2) = (0, 2) changed (3: the operator differs, so
3 sees the integrals).
Usage: python3 checks/check_atom_ss.py
"""
import itertools
import math
import os
import random
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from check_atom_rank import CG, rc  # noqa: E402
from check_fois_atom import Breal, sgn  # noqa: E402
from check_realbasis import U as Ut, Y  # noqa: E402
import lfrank as K  # noqa: E402

FAIL = []


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


T2 = np.array(K.CART2)

# ---------------------------------------------------------------- sphere, real harmonics of any l
XS, WS = np.polynomial.legendre.leggauss(18)
NPH = 36
TH, PH, WT = [], [], []
for x, w in zip(XS, WS):
    for j in range(NPH):
        TH.append(math.acos(x))
        PH.append(2 * math.pi * j / NPH)
        WT.append(w * 2 * math.pi / NPH)
TH, PH, WT = np.array(TH), np.array(PH), np.array(WT)
PTS = np.stack([np.sin(TH) * np.cos(PH), np.sin(TH) * np.sin(PH), np.cos(TH)], axis=1)
_HC = {}


def harm(l):
    """the real harmonics r_(l, i) at the points: [i, point] (r = sum_m U^r[m, i] Y_lm, section 24, item 1)"""
    if l not in _HC:
        Yc = np.array([[Y(l, m, t, p) for t, p in zip(TH, PH)] for m in range(-l, l + 1)])
        U = np.array([[c[m] for c in Ut(l, with_i=False)] for m in range(-l, l + 1)])
        _HC[l] = np.real_if_close(np.einsum("mi,mp->ip", U, Yc)).real
    return _HC[l]


def C2():
    return math.sqrt(4 * math.pi / 5) * harm(2)


def E(kap, a, b):
    return ((1j) ** (a % 2 - kap % 2 - b % 2) * rc(a, kap, b)).real


def ck(k):
    return math.sqrt(math.factorial(2 * k + 5) / (20 * math.factorial(2 * k)))


def tensors(a, b, c, d, kap=2):
    """T^(k1 k2 kap)[q, i, j, k, l] of section 19.5 (d) for all (k1, k2)"""
    out = {}
    for k1 in range(abs(a - b), a + b + 1):
        for k2 in range(abs(c - d), c + d + 1):
            if abs(k1 - k2) <= kap <= k1 + k2:
                out[k1, k2] = np.einsum("xyq,xji,ylk->qijkl", Breal(k1, k2, kap), Breal(k1, b, a), Breal(k2, d, c),
                                        optimize=True)
    return out


def reduce(a, b, c, d, X):
    """x^(k1 k2) of section 19.5 (d) and the rest"""
    out, rest = {}, X.copy()
    for (k1, k2), T in tensors(a, b, c, d).items():
        x = (2 * k1 + 1) * (2 * k2 + 1) / ((2 * a + 1) * (2 * c + 1) * 5) * np.sum(T * X)
        rest = rest - x * T
        out[k1, k2] = x
    return out, np.abs(rest).max()


def assemble(a, b, c, d, x):
    T = tensors(a, b, c, d)
    return sum(v * T[k] for k, v in x.items() if k in T)


# ---------------------------------------------------------------- 1. pointwise
def part1():
    print("== 1. the kernel at fixed r1 != r2, reduced: only (k, k+2) / (k+2, k), the closed form")
    worst, worst_c, rest_max, n = 0.0, 0.0, 0.0, 0
    for r1, r2 in ((0.35, 1.0), (1.0, 0.35)):
        D = r1 * PTS[:, None, :] - r2 * PTS[None, :, :]
        r = np.sqrt((D ** 2).sum(-1))
        d = (np.eye(3)[None, None] * (r ** 2)[..., None, None] - 3 * D[..., :, None] * D[..., None, :]) / (r ** 5)[..., None, None]
        dq = np.einsum("qab,xyab->qxy", T2, d)
        A = {(a, b): np.einsum("ix,jx,x->ijx", harm(a), harm(b), WT) for a in range(4) for b in range(4)}
        Yab = {k: np.einsum("ijx,qxy->qijy", v, dq, optimize=True) for k, v in A.items()}
        for (a, b), (c, dd) in itertools.product(A, A):
            if (a + b + c + dd) % 2:
                continue
            X = np.einsum("qijy,kly->qijkl", Yab[a, b], A[c, dd], optimize=True)
            x, rest = reduce(a, b, c, dd, X)
            rest_max = max(rest_max, rest)
            for (k1, k2), v in x.items():
                want = 0.0
                if k2 == k1 + 2 and r1 < r2:
                    want = -ck(k1) * E(k1, a, b) * E(k2, c, dd) * r1 ** k1 / r2 ** (k1 + 3)
                if k1 == k2 + 2 and r1 > r2:
                    want = -ck(k2) * E(k1, a, b) * E(k2, c, dd) * r2 ** k2 / r1 ** (k2 + 3)
                worst = max(worst, abs(v - want))
                if want and min(k1, k2) >= 1:
                    kk = min(k1, k2)
                    worst_c = max(worst_c, abs(v - want / ck(kk) * ck(0)))
                n += 1
    ok(f"1. {n} reduced integrals (all quartets l <= 3, both orders): closed form {worst:.1e}, rest {rest_max:.1e}",
       worst < 1e-9 and rest_max < 1e-9)
    ok(f"control: the factor of k = 0 for every k: {worst_c:.2f} (must be > 0.1)", worst_c > 0.1)


# ---------------------------------------------------------------- radial functions, Hankel transforms
RG, RW = np.polynomial.legendre.leggauss(500)
RMAX = 8.0
RR = (RG + 1) * RMAX / 2
RW = RW * RMAX / 2
KG, KW = np.polynomial.legendre.leggauss(700)
KMAX = 40.0
KK = (KG + 1) * KMAX / 2
KW = KW * KMAX / 2


def sph_jn(l, x):
    x = np.asarray(x, float)
    out = np.zeros_like(x)
    small = x < 6
    xs = x[small]
    # series: x^l sum (-x^2/2)^n / (n! (2l + 2n + 1)!!)
    df = 1.0
    for j in range(1, 2 * l + 2, 2):
        df *= j
    term = xs ** l / df
    s = term.copy()
    for n in range(1, 60):
        term = term * (-xs * xs / 2) / (n * (2 * l + 2 * n + 1))
        s = s + term
    out[small] = s
    xb = x[~small]
    j0, j1 = np.sin(xb) / xb, np.sin(xb) / xb ** 2 - np.cos(xb) / xb
    if l == 0:
        out[~small] = j0
    else:
        for m in range(1, l):
            j0, j1 = j1, (2 * m + 1) / xb * j1 - j0
        out[~small] = j1
    return out


_J = {}


def jmat(l):
    if l not in _J:
        _J[l] = sph_jn(l, np.outer(KK, RR))         # [k, r]
    return _J[l]


class Shell:
    def __init__(self, l, alpha):
        self.l, self.alpha = l, alpha

    def R(self, r):
        return r ** self.l * np.exp(-self.alpha * r * r)


def true_X(sa, sb, sc, sd):
    """X_q[i, j, k, l] = <a_i b_j| d^q |c_k d_l> by the Fourier transform (no expansion in r)"""
    a, b, c, d = sa.l, sb.l, sc.l, sd.l
    fab = sa.R(RR) * sb.R(RR) * RR ** 2 * RW
    fcd = sc.R(RR) * sd.R(RR) * RR ** 2 * RW
    Gab = {k: np.einsum("ip,jp,mp,p->ijm", harm(a), harm(b), harm(k), WT) for k in range(abs(a - b), a + b + 1)}
    Gcd = {k: np.einsum("ip,jp,mp,p->ijm", harm(c), harm(d), harm(k), WT) for k in range(abs(c - d), c + d + 1)}
    X = np.zeros((5, 2 * a + 1, 2 * b + 1, 2 * c + 1, 2 * d + 1), complex)
    pref = (2 * math.pi) ** -3 * (4 * math.pi) ** 3 * math.sqrt(2 / 3)
    for k1, G1 in Gab.items():
        F1 = jmat(k1) @ fab
        for k2, G2 in Gcd.items():
            if abs(k1 - k2) > 2 or (k1 + k2) % 2:
                continue
            F2 = jmat(k2) @ fcd
            rad = np.sum(KW * KK ** 2 * F1 * F2)
            Gam = np.einsum("mp,qp,np,p->mqn", harm(k1), C2(), harm(k2), WT)
            X += pref * (1j) ** k1 * (-1j) ** k2 * rad * np.einsum("ijm,mqn,kln->qijkl", G1, Gam, G2)
    return X.real


def shell_x(sa, sb, sc, sd):
    """the radial formula of 1 integrated over r1 < r2 and r1 > r2"""
    a, b, c, d = sa.l, sb.l, sc.l, sd.l
    out = {}
    for k1 in range(abs(a - b), a + b + 1):
        for k2 in range(abs(c - d), c + d + 1):
            if not abs(k1 - k2) <= 2 <= k1 + k2:
                continue
            if k2 == k1 + 2:
                k, inner, outer = k1, (sa, sb), (sc, sd)
            elif k1 == k2 + 2:
                k, inner, outer = k2, (sc, sd), (sa, sb)
            else:
                out[k1, k2] = 0.0
                continue
            # int dr_out P P (r_out) r_out^-(k+3) int_0^r_out P P (r_in) r_in^k
            g, gw = np.polynomial.legendre.leggauss(120)
            tot = 0.0
            for ro, wo in zip(RR, RW):
                rin = (g + 1) * ro / 2
                win = gw * ro / 2
                inner_int = np.sum(win * inner[0].R(rin) * inner[1].R(rin) * rin ** 2 * rin ** k)
                tot += wo * outer[0].R(ro) * outer[1].R(ro) * ro ** 2 * ro ** -(k + 3) * inner_int
            out[k1, k2] = -ck(k) * E(k1, a, b) * E(k2, c, d) * tot
    return out


def contact_X(sa, sb, sc, sd, sign=1.0):
    a, b, c, d = sa.l, sb.l, sc.l, sd.l
    rad = np.sum(RW * sa.R(RR) * sb.R(RR) * sc.R(RR) * sd.R(RR) * RR ** 2)
    ang = np.einsum("ip,jp,qp,kp,lp,p->qijkl", harm(a), harm(b), C2(), harm(c), harm(d), WT, optimize=True)
    return sign * 4 * math.pi * math.sqrt(2 / 3) * rad * ang


def part2():
    print("== 2. the contact term: true (Fourier) = shells + 4 pi (n n - delta/3) delta^3")
    shells = [Shell(0, 0.7), Shell(1, 0.6), Shell(1, 1.3), Shell(2, 0.9), Shell(3, 0.8)]
    worst, ctrl, rest_t, n = 0.0, 0.0, 0.0, 0
    reach = set()
    rng = random.Random(3)
    quartets = [q for q in itertools.product(range(len(shells)), repeat=4)
                if sum(shells[i].l for i in q) % 2 == 0 and shells[q[0]].l + shells[q[1]].l <= 4
                and shells[q[2]].l + shells[q[3]].l <= 4]
    quartets = rng.sample(quartets, 60) + [(1, 1, 1, 1), (0, 0, 3, 3), (1, 2, 1, 2), (0, 1, 1, 0), (4, 1, 1, 1)]
    for q in quartets:
        sa, sb, sc, sd = (shells[i] for i in q)
        a, b, c, d = sa.l, sb.l, sc.l, sd.l
        xt, r1 = reduce(a, b, c, d, true_X(sa, sb, sc, sd))
        xc, r2 = reduce(a, b, c, d, contact_X(sa, sb, sc, sd))
        xs = shell_x(sa, sb, sc, sd)
        rest_t = max(rest_t, r1, r2)
        for k in xt:
            worst = max(worst, abs(xt[k] - xs.get(k, 0) - xc[k]))
            ctrl = max(ctrl, abs(xt[k] - xs.get(k, 0) + xc[k]))
            if abs(xc[k]) > 1e-8:
                reach.add(k)
            n += 1
    ok(f"2. {len(quartets)} quartets (s, p, p', d, f; Gaussian radial parts), {n} reduced integrals: "
       f"true - shells - contact {worst:.1e}; rest {rest_t:.1e}", worst < 1e-7 and rest_t < 1e-7)
    print(f"     the contact term reaches (k1, k2) = {sorted(reach)}")
    ok(f"control: the contact term with the opposite sign: {ctrl:.2f} (must be > 0.01)", ctrl > 0.01)


# ---------------------------------------------------------------- 3. H_SS on determinants
SM = [np.array([[0, .5], [.5, 0]]), np.array([[0, -.5j], [.5j, 0]]), np.array([[.5, 0], [0, -.5]])]


def ham_ss(shells, Xof, nel):
    """H = sum_q sum_ab T_(q,ab) sum d^q(pq|rs) N[s_a(pq) s_b(rs)] on the determinants of nel electrons"""
    off, no = [], 0
    for s in shells:
        off.append(no)
        no += 2 * s.l + 1
    D = np.zeros((5, no, no, no, no))
    for qd in itertools.product(range(len(shells)), repeat=4):
        if sum(shells[i].l for i in qd) % 2:
            continue
        X = Xof(qd)
        sl = [slice(off[i], off[i] + 2 * shells[i].l + 1) for i in qd]
        D[:, sl[0], sl[1], sl[2], sl[3]] = X
    dab = np.einsum("zab,zpqrs->abpqrs", T2, D)          # d_ab(pq|rs)
    nso = 2 * no
    W = np.zeros((nso,) * 4, complex)          # coefficient of a+_P a+_R a_S a_Q
    for a_, b_ in itertools.product(range(3), repeat=2):
        W += np.einsum("pqrs,AB,CD->pAqBrCsD", dab[a_, b_], SM[a_], SM[b_]).reshape((nso,) * 4)
    dets = [sum(1 << u for u in c) for c in itertools.combinations(range(nso), nel)]
    ix = {d: i for i, d in enumerate(dets)}
    Mx = np.zeros((len(dets), len(dets)), complex)
    nz = {}
    for P, Q, R, S_ in np.argwhere(np.abs(W) > 1e-14):
        nz.setdefault((Q, S_), []).append((P, R, W[P, Q, R, S_]))
    for j, d in enumerate(dets):
        for (Q, S_), lst in nz.items():
            if not d >> Q & 1:
                continue
            d1 = d ^ (1 << Q)
            if not d1 >> S_ & 1:
                continue
            f1 = sgn(d, Q) * sgn(d1, S_)
            d2 = d1 ^ (1 << S_)
            for P, R, v in lst:
                if d2 >> R & 1:
                    continue
                d3 = d2 | (1 << R)
                if d3 >> P & 1:
                    continue
                d4 = d3 | (1 << P)
                Mx[ix[d4], j] += f1 * sgn(d2, R) * sgn(d3, P) * v
    return Mx


def part3():
    print("== 3. H_SS on determinants: the true integrals and those of the shells give the same operator")
    cases = [("p p', 2 electrons", [Shell(1, 0.6), Shell(1, 1.3)], 2), ("p p', 3 electrons", [Shell(1, 0.6), Shell(1, 1.3)], 3),
             ("p d, 2 electrons", [Shell(1, 0.7), Shell(2, 0.9)], 2), ("d, 2 electrons", [Shell(2, 0.8)], 2),
             ("s p, 2 electrons", [Shell(0, 0.5), Shell(1, 0.9)], 2)]
    for name, shells, nel in cases:
        cache = {}

        def Xt(qd):
            if ("t", qd) not in cache:
                cache["t", qd] = true_X(*(shells[i] for i in qd))
            return cache["t", qd]

        def Xs(qd):
            if ("s", qd) not in cache:
                ls = [shells[i].l for i in qd]
                cache["s", qd] = assemble(*ls, shell_x(*(shells[i] for i in qd)))
            return cache["s", qd]

        Ht = ham_ss(shells, Xt, nel)
        Hs = ham_ss(shells, Xs, nel)
        if name.startswith("p p', 2"):
            def Xb(qd):
                ls = [shells[i].l for i in qd]
                x = shell_x(*(shells[i] for i in qd))
                if (0, 2) in x:
                    x[0, 2] = -x[0, 2]
                return assemble(*ls, x)
            bad = np.abs(ham_ss(shells, Xb, nel) - Ht).max()
            ok(f"control: {name}, the part (0, 2) of the shells with the opposite sign: H off by {bad:.1e} "
               f"(must be > 1e-3)", bad > 1e-3)
        gap = max(np.abs(Xt(qd) - Xs(qd)).max() for qd in [k[1] for k in list(cache) if k[0] == "t"])
        ok(f"3. {name}: {Ht.shape[0]} determinants, |H(true) - H(shells)| = {np.abs(Ht - Hs).max():.1e} "
           f"(|H| = {np.abs(Ht).max():.2f}); the integrals differ by up to {gap:.3f} (must be > 0.01)",
           np.abs(Ht - Hs).max() < 1e-8 and gap > 0.01 and np.abs(Ht).max() > 0.01)


def main():
    part1()
    part2()
    part3()
    print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks passed")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
