#!/usr/bin/env python3
"""The blocks of J for atoms (docs/SHELL_ENGINE.md section 26, item 4; hexpr R38, item 3 (e), step 2 of
notes/PLAN_rank_atoms_20261217_ja.md). numpy.

LS CSFs Psi with components (g, M_S), g in the basis t of L (as the shells of the tables give them), are turned into
|(L S) J M> = sum <L M_L S M_S|J M> |L M_L> |S M_S>,  |L M_L> = sum_g conj(U^t)[M_L, g] |g>  (U^t of section 24, item 1).
For an operator T^(kappa k) of section 19.1 with reduced element R = <Psi||T||Phi> (components q in the order of r,
section 26, item 1; spin components mu spherical):

 * scalars (section 19.4, 19.5):  <(LS)JM| sum V T^(11) |(L'S')J'M'> = delta_JJ' delta_MM' i (-1)^(L+S'+J) sqrt([L][S]) {L S J; S' L' 1} R,
                                  <(LS)JM| sum W T^(22) |(L'S')J'M'> = delta_JJ' delta_MM'   (-1)^(L+S'+J) sqrt([L][S]) {L S J; S' L' 2} R;
 * a vector F_u of the hyperfine kinds, spherical F_Q (F_(+1) = -(F_x + i F_y)/sqrt2, F_0 = F_z, F_(-1) = (F_x - i F_y)/sqrt2):
       <(LS)JM| F_Q |(L'S')J'M'> = f <1 Q J' M'|J M> sqrt([L][S][1][J']) {kappa k 1; L' S' J'; L S J} R,
       f = i (pso: F_u = l_u g(r), kappa k = 10), 1 (fc: F_u = delta(r) s_u, 01), -sqrt(5/3) (sd: F_u = sum_b d_ub s_b, 21).

Checks, on determinants of the real orbitals r (Coulomb with random radial integrals of section 24, item 5, plus
zeta l.s with random zeta per shell):
 1. the spectrum of H on all determinants of a configuration = the eigenvalues of the J blocks built from the formula,
    each 2J + 1 times (p^2, p^3, d^2, d^3, 2p 3d, 2s 2p, 3d 4s); the blocks are real;
 2. the reduced elements R taken from the determinants have no rest in the Wigner-Eckart form;
 3. the hyperfine operators pso, fc, sd: every element between the J states of a configuration, J' != J included,
    equals the formula (p^2, p^3, d^2, 2p 3d, 2s 2p, 3d 4s);
 4. the scalar formulas are the vector formula with K = 0: the constants -i sqrt3 and sqrt5 of the 9j form.
    and the blocks equal H between the J states on determinants, element by element.
Controls: U^r in place of U^t (H between the J states is not real); the sign (-1)^(L'+S+J) in place of (-1)^(L+S'+J)
(the elements fail; the spectrum does not see it, the change is a sign (-1)^(L-S) per term).
Usage: python3 checks/check_atom_j.py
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
import check_atom_rank as AR  # noqa: E402
from check_atom_rank import CG, H, PTS, WT, lop  # noqa: E402
from check_fois_atom import Atom, Breal, apply_ham, sgn  # noqa: E402
from check_realbasis import U as Ut  # noqa: E402
from atom import sixj, val  # noqa: E402
import lfrank as K  # noqa: E402

FAIL = []
TOL = 1e-9


def ok(msg, cond):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


def six(*a):
    """6j, doubled arguments"""
    return val(float(sixj(*a)))


def nine(a, b, c, d, e, f, g, h, i):
    """9j, doubled arguments: sum_x (-1)^(2x) [x] {a b c; f i x} {d e f; b x h} {g h i; x a d}"""
    t = 0.0
    for x in range(0, 41):
        if all(abs(p - q) <= x <= p + q and (p + q + x) % 2 == 0 for p, q in ((a, i), (b, f), (d, h))):
            t += (-1) ** x * (x + 1) * six(a, b, c, f, i, x) * six(d, e, f, b, x, h) * six(g, h, i, x, a, d)
    return t


def Umat(l, basis="t"):
    """rows m = -l..l, columns the components (t or r)"""
    U = np.array([[c[m] for c in Ut(l)] for m in range(-l, l + 1)])
    return U if basis == "t" else U * ((-1j) ** (l % 2))


# ---------------------------------------------------------------- configurations and their CSFs
class Config:
    """shells (l, n electrons); determinants of the configuration in the real basis r, spin-orbital u = 2 p + s"""

    def __init__(self, shells, rng):
        self.shells = shells
        self.at = Atom([l for l, _ in shells])
        at = self.at
        self.nso = 2 * at.no
        per = []
        for a, (l, n) in enumerate(shells):
            us = [2 * (at.off[a] + i) + s for i in range(2 * l + 1) for s in (0, 1)]
            per.append([sum(1 << u for u in c) for c in itertools.combinations(us, n)])
        self.dets = sorted(sum(c) for c in itertools.product(*per))
        self.ix = {d: i for i, d in enumerate(self.dets)}
        self.rng = rng

    def vec(self, d):
        v = np.zeros(len(self.dets), complex)
        for k, c in d.items():
            v[self.ix[k]] += c
        return v

    # -------- operators as matrices on the determinants of the configuration
    def one_body(self, X):
        """X[u, v]: sum X a+_u a_v, restricted to the configuration"""
        n = len(self.dets)
        Mx = np.zeros((n, n), complex)
        nz = np.argwhere(np.abs(X) > 1e-15)
        for j, d in enumerate(self.dets):
            for u, v in nz:
                if not d >> v & 1:
                    continue
                d1 = d ^ (1 << v)
                if d1 >> u & 1:
                    continue
                d2 = d1 | (1 << u)
                if d2 in self.ix:
                    Mx[self.ix[d2], j] += X[u, v] * sgn(d, v) * sgn(d1, u)
        return Mx

    def coulomb(self):
        at = self.at
        N = len(at.ls)
        R = {}
        for a, b, c, d in itertools.product(range(N), repeat=4):
            key = (max(a, b), min(a, b), max(c, d), min(c, d))
            key = max(key, key[2:] + key[:2])
            for k in range(8):
                R.setdefault(key + (k,), self.rng.uniform(0.1, 1))
        gc = at.coulomb(R)                                      # in |l m>
        Ur = at.Ur()
        g = np.einsum("pi,qj,rk,sl,pqrs->ijkl", Ur.conj(), Ur, Ur.conj(), Ur, gc, optimize=True)
        n = len(self.dets)
        Mx = np.zeros((n, n), complex)
        h = np.zeros((at.no, at.no), complex)
        for j, d in enumerate(self.dets):
            for e, v in apply_ham(h, g, {d: 1.0}).items():
                if e in self.ix:
                    Mx[self.ix[e], j] += v
        return Mx

    def spin_orbital(self, ang, spin, radial):
        """X[u, v] = sum over shells a, d: radial[a, d] ang[(la, ld)][i, l] spin[s, t]"""
        at = self.at
        X = np.zeros((self.nso, self.nso), complex)
        for a, d in itertools.product(range(len(at.ls)), repeat=2):
            A = ang(at.ls[a], at.ls[d])
            if A is None or radial.get((a, d), 0) == 0:
                continue
            for i in range(2 * at.ls[a] + 1):
                for l_ in range(2 * at.ls[d] + 1):
                    for s in range(2):
                        for t in range(2):
                            X[2 * (at.off[a] + i) + s, 2 * (at.off[d] + l_) + t] += radial[a, d] * A[i, l_] * spin[s, t]
        return X

    # -------- CSFs: [(label, L, 2S, array [g, M_S index (M = S - index), determinant])]
    def csfs(self):
        at, sh = self.at, self.shells
        out = []
        if len(sh) == 1:
            l, n = sh[0]
            st, T, _ = AR.build(l, AR.load({1: "shellops_p.json", 2: "shellops_d.json"}[l]))
            for t, v in st[n].items():
                # the dense vector over 2^(2(2l+1)) determinants -> the configuration
                w = np.zeros(v.shape[:2] + (len(self.dets),), complex)
                for d in range(v.shape[-1]):
                    if np.abs(v[..., d]).max() > 0:
                        w[..., self.ix[d]] = v[..., d]
                out.append((("%s^%d" % ("spdf"[l], n),) + t, t[2] // 2, t[1], w))
            return out
        # two shells with one electron each
        (l1, _), (l2, _) = sh
        for L in range(abs(l1 - l2), l1 + l2 + 1):
            B = Breal(l1, l2, L)
            for S2 in (0, 2):
                w = np.zeros((2 * L + 1, S2 + 1, len(self.dets)), complex)
                for i, j in itertools.product(range(2 * l1 + 1), range(2 * l2 + 1)):
                    for s, s2 in enumerate((1, -1)):
                        for t, t2 in enumerate((1, -1)):
                            u1, u2 = 2 * (at.off[0] + i) + s, 2 * (at.off[1] + j) + t
                            d = (1 << u1) | (1 << u2)
                            ph = sgn(0, u2) * sgn(1 << u2, u1)   # a+_u1 a+_u2 |0>
                            for mi in range(S2 + 1):
                                c = CG(1, s2, 1, t2, S2, S2 - 2 * mi)
                                if c:
                                    w[:, mi, self.ix[d]] += B[i, j, :] * c * ph
                out.append((("pair", L, S2), L, S2, w))
        return out


# ---------------------------------------------------------------- reduced elements and the J states
def reduced(Psi, Phi, comps, kap, k2):
    """R and the rest: <Psi g M|T_(q mu)|Phi g' M'> = B^t(kappa L' -> L)[(q, g'), g] <k mu S' M'|S M> R;
    comps[(q, mu)] = the operator matrix on the determinants"""
    _, L, S2, v = Psi
    _, L1, S21, w = Phi
    if not abs(L - L1) <= kap <= L + L1 or not abs(S2 - S21) <= k2 <= S2 + S21:
        rest = max(np.abs(np.einsum("gmd,de,hne->gmhn", v.conj(), Mx, w)).max() for Mx in comps.values())
        return 0.0, rest
    B = Breal(kap, L1, L)
    acc, want = 0.0, []
    els = {}
    for (q, mu), Mx in comps.items():
        el = np.einsum("gmd,de,hne->gmhn", v.conj(), Mx, w)
        els[q, mu] = el
        cg = np.array([[CG(k2, mu, S21, S21 - 2 * ni, S2, S2 - 2 * mi) for ni in range(S21 + 1)] for mi in range(S2 + 1)])
        base = np.einsum("hg,mn->gmhn", B[q], cg)
        want.append(((q, mu), base))
        acc += np.sum(base * el)
    R = acc / ((2 * L + 1) * (S2 + 1))
    rest = max(np.abs(els[k] - R * b).max() for k, b in want)
    return R, rest


def jstates(term, J2, basis="t"):
    """|(L S) J M> for M = J, J-1, ... as rows over the determinants"""
    _, L, S2, v = term
    U = Umat(L, basis).conj()                 # [M_L + L, g]
    out = np.zeros((J2 + 1, v.shape[-1]), complex)
    for mj in range(J2 + 1):
        M = J2 - 2 * mj
        for ml in range(-L, L + 1):
            for mi in range(S2 + 1):
                ms = S2 - 2 * mi
                c = CG(2 * L, 2 * ml, S2, ms, J2, M)
                if c:
                    out[mj] += c * np.einsum("g,gd->d", U[ml + L], v[:, mi, :])
    return out


def jvals(L, S2):
    return list(range(abs(2 * L - S2), 2 * L + S2 + 1, 2))


SPHS = {2: np.array([[0, -1 / math.sqrt(2)], [0, 0]]), 0: np.array([[0.5, 0], [0, -0.5]]),
        -2: np.array([[0, 0], [1 / math.sqrt(2), 0]])}
SX = np.array([[0, .5], [.5, 0]])
SY = np.array([[0, -.5j], [.5j, 0]])
SZ = np.array([[.5, 0], [0, -.5]])
LCACHE = {}


def ang_l(l1, l2):
    """components (l_z, l_x, l_y) of l between the harmonics r; None unless l1 = l2"""
    if l1 != l2 or l1 == 0:
        return None
    if l1 not in LCACHE:
        L = [AR.lop(l1, u) for u in range(3)]
        LCACHE[l1] = [np.einsum("ip,jp,p->ij", H[l1], L[u], WT) for u in (2, 0, 1)]
    return LCACHE[l1]


def ang_d(l1, l2):
    """d_ab angular, (delta_ab - 3 n_a n_b), between r: [a][b] -> matrix; None if zero by parity"""
    if (l1 + l2) % 2 or not abs(l1 - l2) <= 2 <= l1 + l2:
        return None
    k = np.eye(3)[None] - 3 * PTS[:, :, None] * PTS[:, None, :]
    return [[np.einsum("ip,p,p,jp->ij", H[l1], k[:, a, b], WT, H[l2]) for b in range(3)] for a in range(3)]


def ang_fc(l1, l2):
    if l1 or l2:
        return None
    return np.array([[1.0]])


CONFIGS = [("p^2", [(1, 2)]), ("p^3", [(1, 3)]), ("d^2", [(2, 2)]), ("d^3", [(2, 3)]),
           ("2p 3d", [(1, 1), (2, 1)]), ("2s 2p", [(0, 1), (1, 1)]), ("3d 4s", [(2, 1), (0, 1)])]


def main():
    rng = random.Random(5)
    print("== 1, 2. levels: Coulomb + zeta l.s on determinants against the J blocks")
    ctrl_spec, ctrl_real, elb = 0.0, 0.0, 0.0
    for name, shells in CONFIGS:
        cf = Config(shells, rng)
        at = cf.at
        Hc = cf.coulomb()
        zeta = {(a, a): rng.uniform(0.2, 1.0) for a in range(len(shells))}
        lso = [cf.spin_orbital(lambda a, b, u=u: (None if ang_l(a, b) is None else ang_l(a, b)[u]), SP, zeta)
               for u, SP in ((1, SX), (2, SY), (0, SZ))]   # (l_x s_x, l_y s_y, l_z s_z); ang_l order z x y
        Hso = sum(cf.one_body(X) for X in lso)
        Hfull = Hc + Hso
        ev_full = np.sort(np.linalg.eigvalsh(Hfull))
        # tensor components T^(11)_(q mu) = l_q s_mu, q in (z, x, y)
        comps = {(q, mu): cf.one_body(cf.spin_orbital(lambda a, b, q=q: (None if ang_l(a, b) is None else ang_l(a, b)[q]),
                                                         SPHS[mu], zeta)) for q in range(3) for mu in (2, 0, -2)}
        terms = cf.csfs()
        # orthonormality of the CSFs
        allv = np.vstack([t[3].reshape(-1, t[3].shape[-1]) for t in terms])
        orth = np.abs(allv.conj() @ allv.T - np.eye(allv.shape[0])).max()
        rest_c = rest_so = 0.0
        C = np.zeros((len(terms), len(terms)), complex)
        Rso = np.zeros((len(terms), len(terms)), complex)
        for x, Psi in enumerate(terms):
            for y, Phi in enumerate(terms):
                Rc, r1 = reduced(Psi, Phi, {(0, 0): Hc}, 0, 0)
                C[x, y] = Rc
                Rso[x, y], r2 = reduced(Psi, Phi, comps, 1, 2)
                rest_c, rest_so = max(rest_c, r1), max(rest_so, r2)
        ev_j, ev_bad, imag, elw = [], [], 0.0, 0.0
        for J2 in sorted({j for t in terms for j in jvals(t[1], t[2])}):
            idx = [x for x, t in enumerate(terms) if J2 in jvals(t[1], t[2])]
            Hj = np.zeros((len(idx), len(idx)), complex)
            Hb = np.zeros_like(Hj)
            for a_, x in enumerate(idx):
                for b_, y in enumerate(idx):
                    L, S2 = terms[x][1], terms[x][2]
                    L1, S21 = terms[y][1], terms[y][2]
                    f = math.sqrt((2 * L + 1) * (S2 + 1)) * six(2 * L, S2, J2, S21, 2 * L1, 2)
                    Hj[a_, b_] = C[x, y] * (L == L1 and S2 == S21) + 1j * (-1) ** ((2 * L + S21 + J2) // 2) * f * Rso[x, y]
                    Hb[a_, b_] = C[x, y] * (L == L1 and S2 == S21) + 1j * (-1) ** ((2 * L1 + S2 + J2) // 2) * f * Rso[x, y]
            imag = max(imag, np.abs(Hj.imag).max())
            Jt = [jstates(terms[x], J2)[0] for x in idx]
            Mt = np.array([[a.conj() @ Hfull @ b for b in Jt] for a in Jt])
            elw = max(elw, np.abs(Mt - Hj).max())
            elb = max(elb, np.abs(Mt - Hb).max())
            ev_j += list(np.linalg.eigvalsh(Hj)) * (J2 + 1)
            ev_bad += list(np.linalg.eigvalsh(Hb)) * (J2 + 1)
            # control: the J states with U^r: the matrix of H between them
            Jr = [jstates(terms[x], J2, "r")[0] for x in idx]
            Mr = np.array([[a.conj() @ Hfull @ b for b in Jr] for a in Jr])
            ctrl_real = max(ctrl_real, np.abs(Mr.imag).max())
        ev_j = np.sort(ev_j)
        dif = np.abs(ev_j - ev_full).max() if len(ev_j) == len(ev_full) else 9.0
        dbad = np.abs(np.sort(ev_bad) - ev_full).max() if len(ev_bad) == len(ev_full) else 9.0
        ctrl_spec = max(ctrl_spec, dbad)
        ok(f"1. {name}: {len(cf.dets)} determinants, {len(terms)} terms (orthonormal {orth:.0e}): the J blocks = H between "
           f"the J states {elw:.1e}, spectrum = determinants {dif:.1e}; blocks real {imag:.0e}; rest of the reduced "
           f"elements {max(rest_c, rest_so):.0e}",
           elw < 1e-9 and dif < 1e-9 and imag < 1e-12 and max(rest_c, rest_so) < 1e-9 and orth < 1e-12)
    ok(f"control: (-1)^(L'+S+J) in place of (-1)^(L+S'+J): elements off by {elb:.2f} (must be > 0.01); the spectrum "
       f"is not (a sign (-1)^(L-S) per term): {ctrl_spec:.0e}", elb > 0.01 and ctrl_spec < 1e-9)
    ok(f"control: J states with U^r: H between them has imaginary parts {ctrl_real:.2f} (must be > 0.01)", ctrl_real > 0.01)

    print("== 3. hyperfine vectors between J states, J' != J included")
    worst = {"pso": 0.0, "fc": 0.0, "sd": 0.0}
    count = {"pso": 0, "fc": 0, "sd": 0}
    T2 = np.array(K.CART2)
    for name, shells in CONFIGS:
        if name in ("d^3",):
            continue
        cf = Config(shells, rng)
        terms = cf.csfs()
        rad = {(a, d): rng.uniform(0.3, 1.0) for a in range(len(shells)) for d in range(len(shells))}
        # the Cartesian F_u as matrices; the tensor components T_(q mu)
        F, T = {}, {}
        one = np.eye(2)
        F["pso"] = [cf.one_body(cf.spin_orbital(lambda a, b, u=u: (None if ang_l(a, b) is None else ang_l(a, b)[u]), one, rad))
                    for u in (1, 2, 0)]                       # x, y, z  (ang_l order z, x, y)
        T["pso"] = (1, 0, {(q, 0): cf.one_body(cf.spin_orbital(lambda a, b, q=q: (None if ang_l(a, b) is None else ang_l(a, b)[q]),
                                                              one, rad)) for q in range(3)}, 1j)
        F["fc"] = [cf.one_body(cf.spin_orbital(ang_fc, SP, rad)) for SP in (SX, SY, SZ)]
        T["fc"] = (0, 2, {(0, mu): cf.one_body(cf.spin_orbital(ang_fc, SPHS[mu], rad)) for mu in (2, 0, -2)}, 1.0)
        Fsd = []
        for u in range(3):
            Mx = 0
            for b, SP in zip(range(3), (SX, SY, SZ)):
                Mx = Mx + cf.one_body(cf.spin_orbital(lambda l1, l2, u=u, b=b: (None if ang_d(l1, l2) is None else ang_d(l1, l2)[u][b]),
                                                      SP, rad))
            Fsd.append(Mx)
        F["sd"] = Fsd
        dq = {}
        for q in range(5):
            def aq(l1, l2, q=q):
                A = ang_d(l1, l2)
                return None if A is None else sum(T2[q][a][b] * A[a][b] for a in range(3) for b in range(3))
            for mu in (2, 0, -2):
                dq[q, mu] = cf.one_body(cf.spin_orbital(aq, SPHS[mu], rad))
        T["sd"] = (2, 2, dq, -math.sqrt(5 / 3))
        for kind in ("pso", "fc", "sd"):
            Fx, Fy, Fz = F[kind]
            FQ = {2: -(Fx + 1j * Fy) / math.sqrt(2), 0: Fz, -2: (Fx - 1j * Fy) / math.sqrt(2)}
            kap, k2, comps, f = T[kind]
            for Psi in terms:
                for Phi in terms:
                    R, rest = reduced(Psi, Phi, comps, kap, k2)
                    worst[kind] = max(worst[kind], rest)
                    for J2 in jvals(Psi[1], Psi[2]):
                        A = jstates(Psi, J2)
                        for J21 in jvals(Phi[1], Phi[2]):
                            Bv = jstates(Phi, J21)
                            n9 = math.sqrt((2 * Psi[1] + 1) * (Psi[2] + 1) * 3 * (J21 + 1)) * \
                                nine(2 * kap, k2, 2, 2 * Phi[1], Phi[2], J21, 2 * Psi[1], Psi[2], J2)
                            for Q in (2, 0, -2):
                                el = A.conj() @ FQ[Q] @ Bv.T
                                want = np.array([[CG(2, Q, J21, J21 - 2 * j, J2, J2 - 2 * i) for j in range(J21 + 1)]
                                                 for i in range(J2 + 1)]) * f * n9 * R
                                worst[kind] = max(worst[kind], np.abs(el - want).max())
                                count[kind] += el.size
    ok("3. pso, fc, sd: every element between the J states = f <1 Q J'M'|JM> sqrt([L][S][1][J']) 9j R: " +
       ", ".join(f"{k} {worst[k]:.1e} ({count[k]} elements)" for k in worst), max(worst.values()) < 1e-9)

    print("== 4. the scalar forms are the 9j form with K = 0")
    w = 0.0
    n = 0
    for kap, c in ((1, -1j * math.sqrt(3)), (2, math.sqrt(5))):
        for L, L1, S2, S21 in itertools.product(range(4), range(4), range(5), range(5)):
            if (S2 - S21) % 2 or not abs(L - L1) <= kap <= L + L1 or not abs(S2 - S21) <= 2 * kap <= S2 + S21:
                continue
            for J2 in jvals(L, S2):
                if J2 not in jvals(L1, S21):
                    continue
                a = c * math.sqrt((2 * L + 1) * (S2 + 1) * (J2 + 1)) * nine(2 * kap, 2 * kap, 0, 2 * L1, S21, J2, 2 * L, S2, J2)
                b = (1j if kap == 1 else 1) * (-1) ** ((2 * L + S21 + J2) // 2) * math.sqrt((2 * L + 1) * (S2 + 1)) * \
                    six(2 * L, S2, J2, S21, 2 * L1, 2 * kap)
                w = max(w, abs(a - b))
                n += 1
    ok(f"4. {n} cases: c sqrt([L][S][J]) 9j(K = 0) = (i) (-1)^(L+S'+J) sqrt([L][S]) 6j: {w:.1e}", w < 1e-12)
    print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks passed")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
