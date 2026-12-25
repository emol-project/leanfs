"""The factor of one step with multiplicity and complex irreps (relativistic stage, step 3; hexpr R7), against a
direct computation. Standard library only.

Claim (LeanFS `CMSys.orb_step`, `CMSys.red_step`, `CMSys.shell_tower_red`; for `D = R` `MSys.conj_nineC`): two shells
E (irrep x1) and F (irrep x2) of a group table, the CSFs of n electrons (E on the left)
  |(f Phi) Phi_k, tk> = wed((V_f (x) V_Phi) B^(f Phi -> Phi_k)_tk),
an operator (A B)^theta_s = orbProd_pB(A, B) o (B^(a b -> theta)_s (x) 1) with blocks A on E, B on F. Then

  <Psi_k || (A B)^theta_s || Phi_k>_top = (-1)^(pB k) * sum_(ta, tb) r_A(ta) r_B(tb) * N(ta, tb),

the sums over **all copies** ta of a (x) f -> g and tb of b (x) Phi -> Psi', N the entry of the 9-Gamma
  B^(g Psi' -> Psi_k)_t'^dag (B^(a f -> g)_ta^dag (x) B^(b Phi -> Psi')_tb^dag) P (B^(a b -> theta)_s (x) B^(f Phi -> Phi_k)_tk)
  B^(theta Phi_k -> Psi_k)_top,
P the middle exchange, k the electrons of E in the ket. Every reduced element is read off the maps themselves (the
composite must be a number times the identity: Wigner-Eckart); nothing uses a recoupling formula. The convention is
that of tables/lf (couplings B, the conventions of the shells by the projections P^z_k0 of the table rule).
The groups: T (complex pair E(1), E(2); t (x) t contains t twice), I (h (x) h contains h twice), O* and T* (spinor
irreps directly, no spin factor: G3/2 (x) G3/2 with copies, the complex pair E3/2 of T*), C3 (complex, no
multiplicity). The blocks A, B are the creation operators of the shells and random intertwiners (averaged over the
group). Also: for the tables with D = R (I, O*: real form) every entry N is real (`MSys.conj_nineC`).
Usage: python checks/check_mshell_step.py [--full]
"""
import cmath
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import lftab as LT  # noqa: E402

FAIL = 0
NCHK = 0
TOL = 1e-9


# ------------------------------------------------------------------ small complex linear algebra
def cx(v):
    if isinstance(v, (list, tuple)):
        return complex(v[0], v[1])
    return complex(v)


def cmat(M):
    return [[cx(v) for v in row] for row in M]


def mm(A, B):
    n, k, m = len(A), len(B), len(B[0]) if B else 0
    return [[sum(A[i][l] * B[l][j] for l in range(k)) for j in range(m)] for i in range(n)]


def mv(A, v):
    return [sum(A[i][l] * v[l] for l in range(len(v))) for i in range(len(A))]


def dag(A):
    return [[A[i][j].conjugate() for i in range(len(A))] for j in range(len(A[0]))]


def col(A, j):
    return [row[j] for row in A]


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def kv(u, w):
    return [a * b for a in u for b in w]


def dotc(u, w):
    return sum(a.conjugate() * b for a, b in zip(u, w))


def det(M):
    n = len(M)
    if n == 0:
        return 1.0
    M = [row[:] for row in M]
    d = 1.0
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[p][c]) < 1e-14:
            return 0.0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for j in range(c, n):
                M[r][j] -= f * M[c][j]
    return d


# ------------------------------------------------------------------ the table
class Table:
    def __init__(self, name):
        t = LT.load(os.path.join(os.path.dirname(HERE), "tables", "lf", f"{name}.json"))
        self.name = name
        self.N = t["group"]["order"]
        self.rho = {r["label"]: [cmat(M) for M in r["matrices"]] for r in t["irreps"]}
        self.dim = {r["label"]: r["dim"] for r in t["irreps"]}
        self.labels = [r["label"] for r in t["irreps"]]
        self.cg = {(c["x"], c["y"], c["z"]): [cmat(B) for B in c["cg"]] for c in t["couplings"]}

    def B(self, x, y, z):
        return self.cg.get((x, y, z), [])


def wedge_rep(R, k):
    """The matrices of the k-th exterior power of the representation R, basis the sorted k-subsets."""
    d = len(R[0])
    basis = list(itertools.combinations(range(d), k))
    mats = [[[det([[M[i][j] for j in T] for i in S]) if k else 1.0 for T in basis] for S in basis] for M in R]
    return basis, mats


def decompose(tab, R):
    """Orthonormal isometries V (m x dz) for the irreps in the representation R (list of matrices over the group):
    w_r an orthonormal basis of the image of P^z_00, columns P^z_k0 w_r. Returns [(z, r, V)]."""
    m = len(R[0])
    out = []
    for z in tab.labels:
        dz = tab.dim[z]
        P = {}
        for kk in range(dz):
            P[kk] = [[dz / tab.N * sum(tab.rho[z][g][kk][0].conjugate() * R[g][i][j] for g in range(tab.N))
                      for j in range(m)] for i in range(m)]
        ws = []
        for j in range(m):
            w = col(P[0], j)
            for u in ws:
                c = dotc(u, w)
                w = [a - c * b for a, b in zip(w, u)]
            nw = abs(dotc(w, w)) ** 0.5
            if nw > 1e-8:
                ws.append([a / nw for a in w])
        for r, w in enumerate(ws):
            V = [[0j] * dz for _ in range(m)]
            for kk in range(dz):
                v = mv(P[kk], w)
                for i in range(m):
                    V[i][kk] = v[i]
            out.append((z, r, V))
    assert sum(tab.dim[z] for z, _, _ in out) == m, "decomposition incomplete"
    return out


class Shell:
    def __init__(self, tab, x, kmax):
        self.x, self.d = x, tab.dim[x]
        self.basis, self.rep, self.dec = {}, {}, {}
        for k in range(0, min(kmax, self.d) + 1):
            self.basis[k], self.rep[k] = wedge_rep(tab.rho[x], k)
            self.dec[k] = decompose(tab, self.rep[k])


def create_block(sh, k):
    """a+ : X_x (x) wedge^k -> wedge^(k+1), e_i (x) e_S -> e_i ^ e_S (columns i * dim_k + s)."""
    if k + 1 not in sh.basis:
        return None
    idx = {S: n for n, S in enumerate(sh.basis[k + 1])}
    M = [[0j] * (sh.d * len(sh.basis[k])) for _ in sh.basis[k + 1]]
    for i in range(sh.d):
        for s, S in enumerate(sh.basis[k]):
            if i in S:
                continue
            sign = (-1) ** sum(1 for j in S if j < i)
            M[idx[tuple(sorted(S + (i,)))]][i * len(sh.basis[k]) + s] = sign
    return M


def random_block(tab, sh, a, k, k2, rng):
    """A random intertwiner X_a (x) wedge^k -> wedge^k2 (the average over the group)."""
    m, m2, da = len(sh.basis[k]), len(sh.basis[k2]), tab.dim[a]
    M = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(da * m)] for _ in range(m2)]
    acc = [[0j] * (da * m) for _ in range(m2)]
    for g in range(tab.N):
        X = mm(mm(sh.rep[k2][g], M), dag(kron(tab.rho[a][g], sh.rep[k][g])))
        for i in range(m2):
            for j in range(da * m):
                acc[i][j] += X[i][j] / tab.N
    return acc


def is_intertwiner(tab, sh, a, k, k2, M):
    for g in range(tab.N):
        L = mm(sh.rep[k2][g], M)
        R = mm(M, kron(tab.rho[a][g], sh.rep[k][g]))
        if max(abs(L[i][j] - R[i][j]) for i in range(len(L)) for j in range(len(L[0]))) > 1e-9:
            return False
    return True


def scalar_of(Mfun, dz):
    """The number c with M = c * 1 (dz x dz), and the deviation."""
    M = Mfun
    c = M[0][0]
    dev = max(abs(M[i][j] - (c if i == j else 0)) for i in range(dz) for j in range(dz))
    return c, dev


# ------------------------------------------------------------------ the two shells
def csf_vec(tab, E, F, k, l, eV, fV, f, Phi, Phik, tk, comp):
    """The component comp of the CSF ((f Phi) Phi_k, tk) as a dict over the determinants of E (+) F."""
    B = tab.B(f, Phi, Phik)[tk]
    dPhi = tab.dim[Phi]
    v = {}
    for i_f in range(tab.dim[f]):
        for i_p in range(dPhi):
            c = B[i_f * dPhi + i_p][comp]
            if c == 0:
                continue
            for s, S in enumerate(E.basis[k]):
                a = eV[s][i_f]
                if a == 0:
                    continue
                for t, T in enumerate(F.basis[l]):
                    b = fV[t][i_p]
                    if b == 0:
                        continue
                    key = S + tuple(E.d + j for j in T)
                    v[key] = v.get(key, 0) + c * a * b
    return v


def apply_op(tab, E, F, a, b, theta, s, pB, Ablk, Bblk, ith, vec):
    """orbProd_pB(A, B)((B^(a b -> theta)_s e_ith) (x) vec), vec a dict over determinants (E orbitals first)."""
    Bs = tab.B(a, b, theta)[s]
    db = tab.dim[b]
    out = {}
    for det_, c in vec.items():
        S = tuple(j for j in det_ if j < E.d)
        T = tuple(j - E.d for j in det_ if j >= E.d)
        k, l = len(S), len(T)
        sgn = (-1) ** (pB * k)
        si, ti = E.basis[k].index(S), F.basis[l].index(T)
        for (kA, k2), MA in Ablk.items():
            if kA != k:
                continue
            for (lB, l2), MB in Bblk.items():
                if lB != l:
                    continue
                for ia in range(tab.dim[a]):
                    for ib in range(db):
                        y = Bs[ia * db + ib][ith]
                        if y == 0:
                            continue
                        ca = col(MA, ia * len(E.basis[k]) + si)
                        cb = col(MB, ib * len(F.basis[l]) + ti)
                        for s2, S2 in enumerate(E.basis[k2]):
                            if ca[s2] == 0:
                                continue
                            for t2, T2 in enumerate(F.basis[l2]):
                                if cb[t2] == 0:
                                    continue
                                key = S2 + tuple(E.d + j for j in T2)
                                out[key] = out.get(key, 0) + sgn * c * y * ca[s2] * cb[t2]
    return out


def red_block(tab, sh, a, k, k2, M, g, r2V, f, s0V, ta):
    """r_A(ta): the number of D'.a_(g r') o A o (1 (x) D.b_(f s0)) o B^(a f -> g)_ta."""
    Bt = tab.B(a, f, g)[ta]
    dg = tab.dim[g]
    df = tab.dim[f]
    m = len(sh.basis[k])
    # (1 (x) V_f) B_ta : columns over g, rows (ia, s)
    X = [[sum(Bt[ia * df + jf][cg] * s0V[s][jf] for jf in range(df)) for cg in range(dg)]
         for ia in range(tab.dim[a]) for s in range(m)]
    Y = mm(dag(r2V), mm(M, X))
    return scalar_of(Y, dg)


def nine_num(tab, a, b, f, Phi, g, ta, Psi1, tb, t1, theta, s, Phik, tk, top, Psik):
    """The number N(ta, tb) (column 0 of the composite, which is a number times the identity)."""
    Btop = tab.B(theta, Phik, Psik)[top]
    Bs = tab.B(a, b, theta)[s]
    Btk = tab.B(f, Phi, Phik)[tk]
    Bta = tab.B(a, f, g)[ta]
    Btb = tab.B(b, Phi, Psi1)[tb]
    Bt1 = tab.B(g, Psi1, Psik)[t1]
    da, db_, df, dP = tab.dim[a], tab.dim[b], tab.dim[f], tab.dim[Phi]
    dth, dPk, dg, dP1 = tab.dim[theta], tab.dim[Phik], tab.dim[g], tab.dim[Psi1]
    dPsik = tab.dim[Psik]
    vals = []
    for c0 in range(min(dPsik, 2)):
        # v in theta (x) Phi_k
        v = col(Btop, c0)
        # -> (a b) (f Phi): w[ia, ib, if, ip]
        w = {}
        for ith in range(dth):
            for ik in range(dPk):
                c = v[ith * dPk + ik]
                if c == 0:
                    continue
                for ia in range(da):
                    for ib in range(db_):
                        y = Bs[ia * db_ + ib][ith]
                        if y == 0:
                            continue
                        for jf in range(df):
                            for jp in range(dP):
                                z = Btk[jf * dP + jp][ik]
                                if z == 0:
                                    continue
                                key = (ia, jf, ib, jp)  # after the middle exchange: (a f) (b Phi)
                                w[key] = w.get(key, 0) + c * y * z
        # (a f -> g)^dag (x) (b Phi -> Psi')^dag, then (g Psi' -> Psi_k)^dag
        u = [0j] * dPsik
        for (ia, jf, ib, jp), c in w.items():
            for cg_ in range(dg):
                p = Bta[ia * df + jf][cg_].conjugate()
                if p == 0:
                    continue
                for cp in range(dP1):
                    q = Btb[ib * dP + jp][cp].conjugate()
                    if q == 0:
                        continue
                    for o in range(dPsik):
                        u[o] += c * p * q * Bt1[cg_ * dP1 + cp][o].conjugate()
        vals.append((c0, u))
    c = vals[0][1][0]
    dev = 0.0
    for c0, u in vals:
        for o in range(dPsik):
            dev = max(dev, abs(u[o] - (c if o == c0 else 0)))
    return c, dev


def run(tab, x1, x2, rng, nsample, ops_kind):
    """Random steps between CSFs of the shells E (x1), F (x2)."""
    global FAIL, NCHK
    E, F = Shell(tab, x1, 3), Shell(tab, x2, 3)
    worst, nreal, nimag, done, nnz, nmult, nfirst = 0.0, 0, 0, 0, 0, 0, 0
    # the blocks
    cases = []
    if ops_kind == "create":
        for k in range(0, 3):
            for l in range(0, 3):
                MA, MB = create_block(E, k), create_block(F, l)
                if MA is None or MB is None:
                    continue
                cases.append((x1, x2, {(k, k + 1): MA}, {(l, l + 1): MB}))
    else:
        tries = 0
        while len(cases) < 4 and tries < 200:
            tries += 1
            a, b = rng.choice(tab.labels), rng.choice(tab.labels)
            k, l = rng.randint(0, min(2, E.d)), rng.randint(0, min(2, F.d))
            k2, l2 = rng.choice([kk for kk in (k, k + 1) if kk in E.basis]), rng.choice(
                [ll for ll in (l, l + 1) if ll in F.basis])
            MA, MB = random_block(tab, E, a, k, k2, rng), random_block(tab, F, b, l, l2, rng)
            if max(abs(v) for row in MA for v in row) < 1e-6 or max(abs(v) for row in MB for v in row) < 1e-6:
                continue
            cases.append((a, b, {(k, k2): MA}, {(l, l2): MB}))
    for a, b, Ablk, Bblk in cases:
        (k, k2), MA = next(iter(Ablk.items()))
        (l, l2), MB = next(iter(Bblk.items()))
        assert is_intertwiner(tab, E, a, k, k2, MA) and is_intertwiner(tab, F, b, l, l2, MB)
        thetas = [(th, s) for th in tab.labels for s in range(len(tab.B(a, b, th)))]
        kets = [(f, s0, Phi, s2, Phik, tk) for (f, s0, _) in E.dec[k] for (Phi, s2, _) in F.dec[l]
                for Phik in tab.labels for tk in range(len(tab.B(f, Phi, Phik)))]
        bras = [(g, r1, Psi1, sp, Psik, t1) for (g, r1, _) in E.dec[k2] for (Psi1, sp, _) in F.dec[l2]
                for Psik in tab.labels for t1 in range(len(tab.B(g, Psi1, Psik)))]
        eV = {(z, r): V for z, r, V in E.dec[k]}
        eV2 = {(z, r): V for z, r, V in E.dec[k2]}
        fV = {(z, r): V for z, r, V in F.dec[l]}
        fV2 = {(z, r): V for z, r, V in F.dec[l2]}
        for _ in range(nsample):
            theta, s = rng.choice(thetas)
            f, s0, Phi, s2, Phik, tk = rng.choice(kets)
            tops = [(Psik, top) for Psik in tab.labels for top in range(len(tab.B(theta, Phik, Psik)))]
            if not tops:
                continue
            brs = [br for br in bras if tab.B(a, f, br[0]) and tab.B(b, Phi, br[2])
                   and any(br[4] == P for P, _ in tops)]
            if not brs:
                continue
            br = rng.choice(brs)
            Psik, top = rng.choice([(P, t_) for P, t_ in tops if P == br[4]])
            g, r1, Psi1, sp, _, t1 = br
            pB = rng.randint(0, 1)
            # direct: <bra_o| T (B_top e_c0) > as a matrix over (o, c0)
            dPsik = tab.dim[Psik]
            Btop = tab.B(theta, Phik, Psik)[top]
            dPk = tab.dim[Phik]
            ketv = [csf_vec(tab, E, F, k, l, eV[(f, s0)], fV[(Phi, s2)], f, Phi, Phik, tk, c) for c in range(dPk)]
            brav = [csf_vec(tab, E, F, k2, l2, eV2[(g, r1)], fV2[(Psi1, sp)], g, Psi1, Psik, t1, c)
                    for c in range(dPsik)]
            Mdir = [[0j] * dPsik for _ in range(dPsik)]
            for c0 in range(dPsik):
                res = {}
                for ith in range(tab.dim[theta]):
                    for ik in range(dPk):
                        cc = Btop[ith * dPk + ik][c0]
                        if cc == 0:
                            continue
                        for key, val in apply_op(tab, E, F, a, b, theta, s, pB, Ablk, Bblk, ith, ketv[ik]).items():
                            res[key] = res.get(key, 0) + cc * val
                for o in range(dPsik):
                    Mdir[o][c0] = sum(bv.conjugate() * res.get(key, 0) for key, bv in brav[o].items())
            direct, dev = scalar_of(Mdir, dPsik)
            NCHK += 1
            done += 1
            if dev > 1e-8:
                FAIL += 1
                print("  FAIL (Wigner-Eckart)", tab.name, dev)
            # predicted
            pred = 0j
            first = 0j
            for ta in range(len(tab.B(a, f, g))):
                rA, d1 = red_block(tab, E, a, k, k2, MA, g, eV2[(g, r1)], f, eV[(f, s0)], ta)
                if d1 > 1e-8:
                    FAIL += 1
                    print("  FAIL (reduced A)", d1)
                for tb in range(len(tab.B(b, Phi, Psi1))):
                    rB, d2 = red_block(tab, F, b, l, l2, MB, Psi1, fV2[(Psi1, sp)], Phi, fV[(Phi, s2)], tb)
                    if d2 > 1e-8:
                        FAIL += 1
                        print("  FAIL (reduced B)", d2)
                    N, d3 = nine_num(tab, a, b, f, Phi, g, ta, Psi1, tb, t1, theta, s, Phik, tk, top, Psik)
                    if d3 > 1e-8:
                        FAIL += 1
                        print("  FAIL (9-Gamma not a number)", d3)
                    if abs(N.imag) > 1e-9:
                        nimag += 1
                    else:
                        nreal += 1
                    pred += rA * rB * N
                    if ta == 0 and tb == 0:
                        first = rA * rB * N
            pred *= (-1) ** (pB * k)
            if abs((-1) ** (pB * k) * first - direct) > 1e-6:
                nfirst += 1
            if abs(direct) > 1e-8:
                nnz += 1
                if len(tab.B(a, f, g)) * len(tab.B(b, Phi, Psi1)) > 1:
                    nmult += 1
            worst = max(worst, abs(pred - direct))
            if abs(pred - direct) > TOL:
                FAIL += 1
                print("  FAIL", tab.name, (a, b, theta, s), (f, Phi, Phik, tk), (g, Psi1, Psik, t1, top), pred, direct)
    print(f"  {tab.name} {x1}, {x2} ({ops_kind}): {done} steps ({nnz} nonzero, {nmult} with a sum over copies, "
          f"{nfirst} where the first copies alone are wrong), "
          f"largest difference {worst:.1e}; "
          f"9-Gamma entries real {nreal}, complex {nimag}")
    return nimag


def main(argv):
    global FAIL
    rng = random.Random(20261216)
    n = 40 if "--full" in argv else 12
    print("== one step with multiplicity and complex irreps against a direct computation")
    T = Table("T")
    run(T, "T", "T", rng, n, "create")
    run(T, "E(1)", "T", rng, n, "random")
    run(T, "T", "E(2)", rng, n, "random")
    C3 = Table("C3")
    run(C3, "E(1)", "E(2)", rng, n, "create")
    run(C3, "E(1)", "E(1)", rng, n, "random")
    Ig = Table("I")
    ni = run(Ig, "H", "T1", rng, n // 2, "create")
    ni += run(Ig, "G", "H", rng, n // 2, "random")
    Od = Table("O_double")
    ni += run(Od, "G3/2", "E1/2", rng, n // 2, "create")
    ni += run(Od, "G3/2", "G3/2", rng, n // 2, "random")
    if ni:
        FAIL += 1
        print("  FAIL: a complex 9-Gamma entry for a table with D = R (I, O*)")
    Td = Table("T_double")
    run(Td, "E3/2(1)", "E1/2", rng, n // 2, "create")
    run(Td, "E3/2(1)", "E3/2(2)", rng, n // 2, "random")
    if "--full" in argv:
        run(Ig, "H", "H", rng, n // 4, "random")
        run(Od, "E5/2", "G3/2", rng, n // 2, "create")
    print(f"{NCHK} steps checked")
    print(f"FAILURES {FAIL}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
