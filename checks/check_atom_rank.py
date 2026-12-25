#!/usr/bin/env python3
"""Operators with a rank on atoms in the real basis (docs/SHELL_ENGINE.md section 26, items 1 to 3; hexpr R38, item 3,
step 1 of notes/PLAN_rank_atoms_20261217_ja.md). numpy.

The orbitals are the real harmonics r of section 24, item 1 (Cartesian table, CONST of check_realbasis), the couplings
B^t, the components of an operator of rank kappa in the order of r: (z, x, y) for the axial vector, lfrank.CART2 for
the tensors of rank 2. No Clebsch-Gordan coefficient enters the integrals below: they are quadratures on the sphere
of the Cartesian polynomials, the angular momentum applied by differentiation.

 1. the signs: eps(kappa; a, d) of section 19.2 = eta of section 10 = (-1)^(l_a + l_d + kappa), the exchange sign of
    the couplings zeta(k1, k2, k) = (-1)^(k1 + k2 - k) (l, kappa <= 4);
    the tensors of rank 2: sum_ab T_q[a][b] n_a n_b = sqrt(2/3) C^2_q(n), C^k_q = sqrt(4 pi/[k]) r_(k, q);
 2. one-electron integrals, reduced by section 19.2 (o^kappa(a, d) = (1/[a]) sum B^(kappa d -> a)[(q, l), i] <a_i|o_q|d_l>,
    and the rest of the Wigner-Eckart form zero):
      l (the axial vector, components (l_z, l_x, l_y)):  o = +i sqrt(l(l + 1)) delta(l_a, l_d)        (l <= 3)
      C^k (components in the order of r):                o = i^(p_a - p_k - p_d) rc(a, k, d),
         rc(a, k, d) = sqrt([d]/[a]) <k 0 d 0|a 0>, p_l = l mod 2                                  (a, k, d <= 3)
      the spin-dipolar kernel d_ab = (delta_ab - 3 n_a n_b)/r^3 of hexpr (R29) with T_q:  sum T_q d = -sqrt6 C^2_q / r^3;
 3. section 19.2 assembled on the spin-orbitals of r: sum <a_i|o_q|d_l> <s|s^(k)_mu|s'> a+ a = c o (a+_a a~_d)^(kappa k)
    with c = -eps sqrt(2[a]/[kappa]) (1 or 1/2), a~ component by component (section 24, item 1), for l, C^2 with spin 1,
    C^0 with spin 1 (the contact form), l with spin 0 (pso), all l_a, l_d <= 3; and H_SO = zeta l.s from the shell form
    (section 19.4 with V of the axial vector (z, x, y)) equals the direct operator, levels zeta l/2 and -zeta (l + 1)/2;
 4. the shells p^n and d^n built in the basis r from the a+ of shellops_p.json, shellops_d.json (B^t, spin
    Clebsch-Gordan): orthonormal, a+ acts as the table says (the reduced elements of the standard basis hold in r);
    time reversal (section 20): Theta |T; g, M> = (-1)^(S - M) |T; g, -M> for every component of every term; the one-
    electron operators of 3: Theta H_SO Theta^-1 = H_SO, Theta O Theta^-1 = -O for pso, fc, sd.
Controls: the components (x, y, z) in place of (z, x, y) for l (2); the phase i^(...) left out of C^k (2); eps left
out of c (3); p^n built with the couplings of r (phases i^(...)) in place of B^t (4: time reversal fails).
Usage: python3 checks/check_atom_rank.py   (about 20 seconds)
"""
import itertools
import json
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from check_realbasis import CONST, cart  # noqa: E402
from check_fois_atom import Breal, TabO3  # noqa: E402
from gen_shellops_j import cg as cgR  # noqa: E402
import lfrank as K  # noqa: E402

FAIL = []
LF = os.path.join(ROOT, "tables", "lf")


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def CG(j1, m1, j2, m2, J, M):
    """<j1 m1 j2 m2|J M>, doubled arguments."""
    if m1 + m2 != M or not abs(j1 - j2) <= J <= j1 + j2 or abs(M) > J or (j1 + j2 + J) % 2:
        return 0.0
    return cgR(j1, j2, (j1 + j2 - J) // 2, (j1 - m1) // 2, (j2 - m2) // 2, (J - M) // 2)


def rc(a, k, d):
    return math.sqrt((2 * d + 1) / (2 * a + 1)) * CG(2 * k, 0, 2 * d, 0, 2 * a, 0)


# ---------------------------------------------------------------- the sphere and the Cartesian harmonics
XS, WS = np.polynomial.legendre.leggauss(16)
NPH = 32
PTS, WT = [], []
for x, w in zip(XS, WS):
    for j in range(NPH):
        ph = 2 * math.pi * j / NPH
        s = math.sqrt(1 - x * x)
        PTS.append((s * math.cos(ph), s * math.sin(ph), x))
        WT.append(w * 2 * math.pi / NPH)
PTS, WT = np.array(PTS), np.array(WT)


def poly(l, P):
    """N * cart(l) at the points P (3D, not normalized to the sphere): [component, point]"""
    c = np.array([cart(l, *p) for p in P]).T
    return c * np.array([math.sqrt(n / (d * math.pi)) for n, d in CONST[l]])[:, None]


H = {l: poly(l, PTS) for l in range(4)}


def lop(l, u):
    """(l_u r_i) at the points of the sphere, l = -i r x grad, by central differences of the polynomials
    (fourth order); u in 0, 1, 2 = x, y, z"""
    h = 1e-3
    out = 0
    a, b = (u + 1) % 3, (u + 2) % 3       # l_u = -i (x_a d_b - x_b d_a)
    for comp, coef in ((b, PTS[:, a]), (a, -PTS[:, b])):
        e = np.zeros(3)
        e[comp] = h
        d = (8 * (poly(l, PTS + e) - poly(l, PTS - e)) - (poly(l, PTS + 2 * e) - poly(l, PTS - 2 * e))) / (12 * h)
        out = out + coef[None, :] * d
    return -1j * out


def reduce1(kap, la, ld, O):
    """O[q, i, l] = <a_i|o_q|d_l>: (o, rest) of section 19.2 with B^t"""
    B = Breal(kap, ld, la)                 # [q, l, i]
    o = np.einsum("qli,qil->", B, O) / (2 * la + 1)
    return o, np.abs(O - o * B.transpose(0, 2, 1)).max()


# ---------------------------------------------------------------- 1. signs
def part1():
    print("== 1. signs; the tensors of rank 2")
    tab = TabO3()
    bad = n = 0
    for k, a, d in itertools.product(range(5), repeat=3):
        if not abs(a - d) <= k <= a + d:
            continue
        s = (-1) ** (k + a + d)
        x = Breal(k, d, a)
        bad += K.eps_sign(tab, k, a, d) != s
        bad += np.abs(x - s * math.sqrt((2 * a + 1) / (2 * d + 1)) * Breal(k, a, d).transpose(0, 2, 1)).max() > 1e-12
        bad += np.abs(x - s * Breal(d, k, a).transpose(1, 0, 2)).max() > 1e-12
        n += 1
    ok(f"1. eps = eta = (-1)^(l_a + l_d + kappa), zeta = (-1)^(k1 + k2 - k): {n} triples, {bad} mismatches", bad == 0)
    C2 = H[2] * math.sqrt(4 * math.pi / 5)
    T = np.array(K.CART2)
    lhs = np.einsum("qab,pa,pb->qp", T, PTS, PTS)
    w = np.abs(lhs - math.sqrt(2 / 3) * C2).max()
    ok(f"1. sum_ab T_q[a][b] n_a n_b = sqrt(2/3) C^2_q in the order of r (z2, xz, yz, x2-y2, xy): {w:.1e}", w < 1e-12)
    dk = np.einsum("qab,pab->qp", T, np.eye(3)[None] - 3 * PTS[:, :, None] * PTS[:, None, :])
    w = np.abs(dk + math.sqrt(6) * C2).max()
    ok(f"1. sum_ab T_q[a][b] (delta_ab - 3 n_a n_b) = -sqrt6 C^2_q: {w:.1e}", w < 1e-12)


# ---------------------------------------------------------------- 2. one-electron integrals
def part2():
    print("== 2. one-electron integrals by quadrature, reduced with B^t")
    worst = rest = 0.0
    bad_ctrl = 0.0
    for l in range(1, 4):
        L = [lop(l, u) for u in range(3)]                       # x, y, z
        O = np.array([np.einsum("ip,jp,p->ij", H[l], L[u], WT) for u in (2, 0, 1)])   # z, x, y
        o, r = reduce1(1, l, l, O)
        worst = max(worst, abs(o - 1j * math.sqrt(l * (l + 1))))
        rest = max(rest, r)
        Ox = np.array([np.einsum("ip,jp,p->ij", H[l], L[u], WT) for u in (0, 1, 2)])
        bad_ctrl = max(bad_ctrl, reduce1(1, l, l, Ox)[1])
    ok(f"2. l: o = i sqrt(l(l+1)), l <= 3: {worst:.1e}, rest {rest:.1e}", worst < 1e-8 and rest < 1e-8)
    ok(f"control: components (x, y, z) for l: rest {bad_ctrl:.2f} (must be > 0.1)", bad_ctrl > 0.1)
    worst = rest = 0.0
    ctrl = 0.0
    n = 0
    for k, a, d in itertools.product(range(4), repeat=3):
        if not abs(a - d) <= k <= a + d:
            continue
        Ck = H[k] * math.sqrt(4 * math.pi / (2 * k + 1))
        O = np.einsum("ip,qp,lp,p->qil", H[a], Ck, H[d], WT)
        o, r = reduce1(k, a, d, O)
        f = (1j) ** (a % 2 - k % 2 - d % 2) * rc(a, k, d)
        worst = max(worst, abs(o - f))
        rest = max(rest, r)
        if abs(f) > 1e-9:
            ctrl = max(ctrl, abs(o - rc(a, k, d)))
        n += 1
    ok(f"2. C^k: o = i^(p_a - p_k - p_d) rc(a, k, d), {n} triples a, k, d <= 3: {worst:.1e}, rest {rest:.1e}",
       worst < 1e-12 and rest < 1e-12)
    ok(f"control: the phase i^(...) left out: {ctrl:.2f} (must be > 0.1)", ctrl > 0.1)


# ---------------------------------------------------------------- 3. the shell form of one-electron operators
SPIN = {  # <s|s^(k)_mu|s'> as 2 x 2 matrices, s in (+1/2, -1/2)
    (0, 0): np.eye(2),
    (2, 2): np.array([[0, -1 / math.sqrt(2)], [0, 0]]),
    (2, 0): np.array([[0.5, 0], [0, -0.5]]),
    (2, -2): np.array([[0, 0], [1 / math.sqrt(2), 0]]),
}


def shell_form(kap, k2, la, ld, q, mu):
    """(a+_a a~_d)^(kappa k)_(q mu) as a matrix on (i s, l s'), a~ component by component, spin doubled"""
    B = Breal(la, ld, kap)                 # [i, l, q]
    out = np.zeros((2 * la + 1, 2, 2 * ld + 1, 2), complex)
    for s, s2 in enumerate((1, -1)):
        for t, t2 in enumerate((1, -1)):   # a~_(l, t2) = (-1)^(1/2 - t2) a_(l, -t2)
            c = CG(1, s2, 1, t2, k2, mu)
            if c == 0:
                continue
            sp = 1 - t                      # index of -t2
            sg = 1 if t2 == 1 else -1
            out[:, s, :, sp] += c * sg * B[:, :, q]
    return out.reshape((2 * la + 1) * 2, (2 * ld + 1) * 2)


def direct(O_q, k2, mu):
    """sum <a_i|o_q|d_l> <s|s^(k)_mu|s'> a+ a"""
    return np.kron(O_q, SPIN[k2, mu])


def eps(kap, a, d):
    return (-1) ** (kap + a + d)


def part3():
    print("== 3. section 19.2 on the spin-orbitals of r: sum <o> <s> a+ a = c o (a+ a~)^(kappa k)")
    worst = 0.0
    ctrl = 0.0
    n = 0
    cases = []
    for l in range(1, 4):
        L = [lop(l, u) for u in range(3)]
        O = np.array([np.einsum("ip,jp,p->ij", H[l], L[u], WT) for u in (2, 0, 1)])
        cases += [(1, 2, l, l, O), (1, 0, l, l, O)]          # l s (spin-orbit), l (pso)
    for a, d in itertools.product(range(4), repeat=2):
        for k in (0, 2):
            if abs(a - d) <= k <= a + d and (a + d + k) % 2 == 0:
                Ck = H[k] * math.sqrt(4 * math.pi / (2 * k + 1))
                cases.append((k, 2, a, d, np.einsum("ip,qp,lp,p->qil", H[a], Ck, H[d], WT)))
    for kap, k2, a, d, O in cases:
        o, _ = reduce1(kap, a, d, O)
        c = -eps(kap, a, d) * math.sqrt(2 * (2 * a + 1) / (2 * kap + 1)) * (1.0 if k2 == 0 else 0.5)
        for q in range(2 * kap + 1):
            for mu in range(-k2, k2 + 1, 2):
                lhs = direct(O[q], k2, mu)
                worst = max(worst, np.abs(lhs - c * o * shell_form(kap, k2, a, d, q, mu)).max())
                if eps(kap, a, d) == -1:
                    ctrl = max(ctrl, np.abs(lhs + abs(c) * o * shell_form(kap, k2, a, d, q, mu)).max())
                n += 1
    ok(f"3. {len(cases)} operators (l s, l, C^0 s, C^2 s; l_a, l_d <= 3), {n} components: {worst:.1e}", worst < 1e-8)
    ok(f"control: eps left out of c: {ctrl:.2f} (must be > 0.1)", ctrl > 0.1)
    # H_SO = zeta l.s from section 19.4: c lambda sum_(q mu) V_(q mu) (a+ a~)^(1 1)_(q mu)
    V = K.spin_V([(0, 0, 1), (1, 0, 0), (0, 1, 0)])
    worst = 0.0
    lev = []
    for l in (1, 2, 3):
        L = [lop(l, u) for u in range(3)]
        Sx = np.array([[0, .5], [.5, 0]])
        Sy = np.array([[0, -.5j], [.5j, 0]])
        Sz = np.array([[.5, 0], [0, -.5]])
        Lm = [np.einsum("ip,jp,p->ij", H[l], L[u], WT) for u in range(3)]
        Hd = sum(np.kron(Lm[u], s) for u, s in zip(range(3), (Sx, Sy, Sz)))
        lam = 1j * math.sqrt(l * (l + 1))
        c = -eps(1, l, l) * math.sqrt(2 * (2 * l + 1) / 3) * 0.5
        Hs = sum(V[q][mu] * c * lam * shell_form(1, 2, l, l, q, mu) for q in range(3) for mu in (2, 0, -2))
        worst = max(worst, np.abs(Hd - Hs).max())
        ev = np.sort(np.linalg.eigvalsh(Hs))
        lev.append(np.abs(ev - np.sort([-(l + 1) / 2] * (2 * l) + [l / 2] * (2 * l + 2))).max())
    ok(f"3. H_SO = l.s from the shell form = direct, l <= 3: {worst:.1e}; levels l/2, -(l+1)/2: {max(lev):.1e}",
       worst < 1e-8 and max(lev) < 1e-8)
    return cases


# ---------------------------------------------------------------- 4. the shells in the basis r; time reversal
def load(name):
    with open(os.path.join(LF, name), encoding="utf-8") as fh:
        return json.load(fh)


def build(l, tab, coup=None):
    """states[n] = {term: array [g, MS index, determinant]} on the 2^(2(2l+1)) determinants, spin-orbital u = 2 i + s
    (s = 0 for +1/2), from the a+ of the table: |T g M> = (1/n) sum_(P i s) <T g M|a+_(i s)|P g' M'> a+_(i s) |P g' M'>."""
    coup = coup or Breal
    no = 2 * l + 1
    nso = 2 * no
    dets = 1 << nso
    T = {int(n): [tuple(s) for s in v] for n, v in tab["states"].items()}
    R = {}
    for e in tab["elements"]:
        if e["o"] == 0:
            R[e["ket"][0], tuple(e["bra"][1:]), tuple(e["ket"][1:])] = e["value"]
    st = {0: {T[0][0]: np.zeros((1, 1, dets))}}
    st[0][T[0][0]][0, 0, 0] = 1.0

    sg = [np.array([(-1) ** bin(d & ((1 << u) - 1)).count("1") for d in range(dets)]) for u in range(nso)]
    idx = np.arange(dets)

    def cre(u, vec):
        out = np.zeros_like(vec)
        src = idx[((idx >> u) & 1) == 0]
        out[..., src | (1 << u)] = vec[..., src] * sg[u][src]
        return out

    for n in range(nso):
        st[n + 1] = {}
        for t in T[n + 1]:
            _, S2, L2 = t
            Lt = L2 // 2
            v = np.zeros((2 * Lt + 1, S2 + 1, dets), complex)
            for (n0, c, p), x in R.items():
                if n0 != n or c != t:
                    continue
                _, Sp2, Lp2 = p
                Lp = Lp2 // 2
                B = coup(l, Lp, Lt)                # [i, g', g]
                P = st[n][p]
                for i in range(no):
                    for s, s2 in enumerate((1, -1)):
                        aP = cre(2 * i + s, P)     # [g', M', det]
                        for mi in range(S2 + 1):
                            M = S2 - 2 * mi
                            for mpi in range(Sp2 + 1):
                                Mp = Sp2 - 2 * mpi
                                cgs = CG(1, s2, Sp2, Mp, S2, M)
                                if cgs == 0:
                                    continue
                                v[:, mi, :] += x * cgs * np.einsum("ag,ad->gd", B[i], aP[:, mpi, :])
            st[n + 1][t] = v / (n + 1)
    return st, T, R


def theta(l, vec):
    """time reversal on [..., det]: a+_(i up) -> a+_(i down), a+_(i down) -> -a+_(i up) in place, conjugate"""
    nso = 2 * (2 * l + 1)
    dets = 1 << nso
    img = np.zeros(dets, dtype=int)
    sgn = np.zeros(dets)
    for d in range(dets):
        us = [u for u in range(nso) if d >> u & 1]
        new, s = [], 1
        for u in us:
            i, sp = divmod(u, 2)
            new.append(2 * i + 1 - sp)
            if sp == 1:
                s = -s
        # sort with the sign of the permutation
        perm = sorted(range(len(new)), key=lambda k: new[k])
        inv = sum(1 for x in range(len(perm)) for y in range(x + 1, len(perm)) if perm[x] > perm[y])
        img[d] = sum(1 << u for u in new)
        sgn[d] = s * (-1) ** inv
    out = np.zeros_like(vec)
    out[..., img] = vec.conj() * sgn
    return out


def part4(cases):
    print("== 4. p^n, d^n in the basis r; time reversal")
    for l, name in ((1, "shellops_p.json"), (2, "shellops_d.json")):
        tab = load(name)
        st, T, R = build(l, tab)
        allv = [v.reshape(-1, v.shape[-1]) for n in st for v in st[n].values()]
        Mx = np.vstack(allv)
        orth = np.abs(Mx.conj() @ Mx.T - np.eye(Mx.shape[0])).max()
        im = max(np.abs(v.imag).max() for v in allv)
        ok(f"4. {name}: {Mx.shape[0]} states built in r, orthonormal {orth:.1e}, real (largest imaginary part {im:.1e})",
           orth < 1e-10 and im < 1e-12 and Mx.shape[0] == 1 << (2 * (2 * l + 1)))
        # a+ acts as the table: <T g M|a+_(i s)|P g' M'> = B^t CG R
        worst = 0.0
        no = 2 * l + 1
        for (n0, c, p), x in R.items():
            Tc, Pp = st[n0 + 1][c], st[n0][p]
            B = Breal(l, p[2] // 2, c[2] // 2)
            for i in range(no):
                for s, s2 in enumerate((1, -1)):
                    u = 2 * i + s
                    dets = 1 << (2 * no)
                    idx = np.arange(dets)
                    occ = (idx >> u) & 1
                    sg = np.array([(-1) ** bin(d & ((1 << u) - 1)).count("1") for d in range(dets)])
                    aP = np.zeros_like(Pp)
                    src = idx[occ == 0]
                    aP[..., src | (1 << u)] = Pp[..., src] * sg[src]
                    el = np.einsum("gmd,hnd->gmhn", Tc.conj(), aP)
                    want = np.zeros_like(el)
                    for mi in range(c[1] + 1):
                        for ni in range(p[1] + 1):
                            want[:, mi, :, ni] = x * CG(1, s2, p[1], p[1] - 2 * ni, c[1], c[1] - 2 * mi) * B[i].T
                    worst = max(worst, np.abs(el - want).max())
        ok(f"4. {name}: a+ between the states in r has the elements of the table: {worst:.1e}", worst < 1e-10)
        # time reversal on every component of every term
        worst = 0.0
        for n in st:
            for t, v in st[n].items():
                S2 = t[1]
                th = theta(l, v)
                for mi in range(S2 + 1):
                    M2 = S2 - 2 * mi
                    worst = max(worst, np.abs(th[:, mi, :] - (-1) ** ((S2 - M2) // 2) * v[:, S2 - mi, :]).max())
        ok(f"4. {name}: Theta |T g M> = (-1)^(S-M) |T g -M>, every term: {worst:.1e}", worst < 1e-10)
    # control: the states of p^n with the couplings of the basis r, coupled as if real (i^(...) phases inside)
    def coup_r(l1, L1, L2):
        return np.einsum("ijq->ijq", Breal(l1, L1, L2)) * (1j) ** ((l1 % 2) + (L1 % 2) - (L2 % 2))
    st, T, R = build(1, load("shellops_p.json"), coup_r)
    worst = 0.0
    for n in st:
        for t, v in st[n].items():
            S2 = t[1]
            th = theta(1, v)
            for mi in range(S2 + 1):
                M2 = S2 - 2 * mi
                worst = max(worst, np.abs(th[:, mi, :] - (-1) ** ((S2 - M2) // 2) * v[:, S2 - mi, :]).max())
    ok(f"control: p^n with phases i^(...) in the couplings: time reversal off by {worst:.2f} (must be > 0.1)",
       worst > 0.1)
    # the one-electron operators of part 3 under Theta: as matrices on (i s, l s')
    print("== 4. Theta O Theta^-1 for the one-electron operators")
    # Theta a+_(i s) Theta^-1 = ph(s) a+_(i, -s), ph(+1/2) = 1, ph(-1/2) = -1; same for a
    worst = {"so": 0.0, "pso": 0.0, "fc": 0.0, "sd": 0.0}
    V = K.spin_V([(0, 0, 1), (1, 0, 0), (0, 1, 0)])
    for kap, k2, a, d, O in cases:
        o, _ = reduce1(kap, a, d, O)
        c = -eps(kap, a, d) * math.sqrt(2 * (2 * a + 1) / (2 * kap + 1)) * (1.0 if k2 == 0 else 0.5)
        ops = []
        if kap == 1 and k2 == 2:
            ops.append(("so", sum(V[q][mu] * c * o * shell_form(1, 2, a, d, q, mu) for q in range(3) for mu in (2, 0, -2)), 1))
        elif kap == 1:
            ops += [("pso", c * o * shell_form(1, 0, a, d, q, 0), -1) for q in range(3)]
        else:
            Vs = K.spin_V([(1, 0, 0), (0, 1, 0), (0, 0, 1)])      # s_x, s_y, s_z
            for q in range(2 * kap + 1):
                for u in range(3):
                    ops.append(("fc" if kap == 0 else "sd",
                                sum(Vs[u][mu] * c * o * shell_form(kap, 2, a, d, q, mu) for mu in (2, 0, -2)), -1))
        for nm, Mx, sign in ops:
            n1, n2 = 2 * a + 1, 2 * d + 1
            ph = np.array([1, -1])
            X = Mx.reshape(n1, 2, n2, 2)
            Y = np.zeros_like(X)
            for s in range(2):
                for t in range(2):
                    Y[:, 1 - s, :, 1 - t] = np.conj(X[:, s, :, t]) * ph[s] * ph[t]
            worst[nm] = max(worst[nm], np.abs(Y - sign * X).max())
    ok("4. Theta H_SO Theta^-1 = H_SO; Theta O Theta^-1 = -O for pso, fc, sd: " +
       ", ".join(f"{k} {v:.1e}" for k, v in worst.items()), max(worst.values()) < 1e-8)


def main():
    part1()
    part2()
    cases = part3()
    part4(cases)
    print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks passed")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
