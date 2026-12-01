# Tensor operators on a j-shell (SU(2)), against TensorSys.oneBodyT_reduced and TensorMany.twoBodyT_pair.
# Second quantization on the shell j (doubled angular momenta), Condon-Shortley CG as the (unitary) couplings,
# CSFs of j^n built from the parents with CG and orthonormalized (one convention among many).
#  1. oneBodyT_reduced: the coupled element  sum_{q,M'} (k q z' M'|z M) <Psi_{z t' M}| U^k_q |Phi_{z' s M'}>,
#     U^k_q = sum (k q j m|j m') a+_{m'} a_m  (t = coupling k x j -> j, r_t = 1), equals
#     sum_{parents (z0, r)} c(t', r) kappa_L a(r, s), with c (IsCfp), a (IsSplit2) and kappa_L (IsRecL) computed
#     from their definitions; for all M.
#  2. kappa_L = (-1)^((k+j+z0+z)/2) sqrt((j+1)(z'+1)) {k j j; z0 z z'}  (xL_sixj with mu = 1).
#  3. twoBodyT_pair: sum_{i != j} (h(i) k(j))^K = ((sum h)(sum k))^K - sum (h k)^K on random states.
#  Controls: kappa_L without its sign; the parent sum cut to one parent; (2) without the sign. They must fail.
from math import factorial as f, sqrt
import itertools, random, sys

def tri(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b

def cg(j1, m1, j2, m2, J, M):  # <j1 m1 j2 m2 | J M>, doubled
    if m1 + m2 != M or not tri(j1, j2, J) or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return 0.0
    a = [(j1 + j2 - J)//2, (j1 - j2 + J)//2, (-j1 + j2 + J)//2, (j1 + j2 + J)//2 + 1]
    pre = sqrt((J + 1) * f(a[0]) * f(a[1]) * f(a[2]) / f(a[3]))
    pre *= sqrt(f((j1+m1)//2) * f((j1-m1)//2) * f((j2+m2)//2) * f((j2-m2)//2) * f((J+M)//2) * f((J-M)//2))
    s = 0.0
    for z in range(0, a[3]):
        d = [z, (j1+j2-J)//2 - z, (j1-m1)//2 - z, (j2+m2)//2 - z, (J-j2+m1)//2 + z, (J-j1-m2)//2 + z]
        if min(d) < 0: continue
        s += (-1)**z / (f(d[0]) * f(d[1]) * f(d[2]) * f(d[3]) * f(d[4]) * f(d[5]))
    return pre * s

def D(a, b, c): return f((a+b-c)//2) * f((a-b+c)//2) * f((-a+b+c)//2) / f((a+b+c)//2 + 1)
def sixj(a, b, c, d, e, g):  # {a b c; d e g}, Racah's formula
    if not (tri(a, b, c) and tri(a, e, g) and tri(d, b, g) and tri(d, e, c)): return 0.0
    t = [(a+b+c)//2, (a+e+g)//2, (d+b+g)//2, (d+e+c)//2]; u = [(a+b+d+e)//2, (a+c+d+g)//2, (b+c+e+g)//2]
    s = sum((-1)**k * f(k+1) / (f(k-t[0]) * f(k-t[1]) * f(k-t[2]) * f(k-t[3]) * f(u[0]-k) * f(u[1]-k) * f(u[2]-k))
            for k in range(max(t), min(u) + 1))
    return s * sqrt(D(a, b, c) * D(a, e, g) * D(d, b, g) * D(d, e, c))

# ---- Fock space of one shell: a determinant is a sorted tuple of m (doubled); a+_{i1} ... a+_{ik} |0>, i1 < ... < ik
def cre(m, v):
    out = {}
    for det, c in v.items():
        if m in det: continue
        sgn = (-1) ** sum(1 for x in det if x < m)
        nd = tuple(sorted(det + (m,)))
        out[nd] = out.get(nd, 0.0) + sgn * c
    return out
def ann(m, v):
    out = {}
    for det, c in v.items():
        if m not in det: continue
        sgn = (-1) ** sum(1 for x in det if x < m)
        nd = tuple(x for x in det if x != m)
        out[nd] = out.get(nd, 0.0) + sgn * c
    return out
def add(u, v, s=1.0):
    w = dict(u)
    for k_, c in v.items(): w[k_] = w.get(k_, 0.0) + s * c
    return w
def scal(v, s): return {k_: s * c for k_, c in v.items()}
def dot(u, v): return sum(c * v.get(k_, 0.0) for k_, c in u.items())

def csfs(j, nmax):
    """states[n][(J, alpha)][M] for j^n, built as sum CG a+_m |parent>, orthonormalized at each J."""
    states = {0: {(0, 0): {0: {(): 1.0}}}}
    for n in range(nmax):
        new = {}
        Js = sorted({J for (J0, _) in states[n] for J in range(abs(j - J0), j + J0 + 1, 2)})
        for J in Js:
            cands = []  # each candidate: dict M -> vector (covariant family)
            for (J0, al), fam in states[n].items():
                if not tri(j, J0, J): continue
                famJ = {}
                for M in range(-J, J + 1, 2):
                    v = {}
                    for m in range(-j, j + 1, 2):
                        M0 = M - m
                        if abs(M0) > J0: continue
                        c = cg(j, m, J0, M0, J, M)
                        if c: v = add(v, scal(cre(m, fam[M0]), c))
                    famJ[M] = v
                cands.append(famJ)
            basis = []
            for fam in cands:  # Gram-Schmidt with M-independent coefficients (Wigner-Eckart)
                v = dict(fam)
                for b in basis:
                    ov = dot(b[J], v[J])
                    v = {M: add(v[M], b[M], -ov) for M in v}
                nrm = sqrt(max(dot(v[J], v[J]), 0.0))
                if nrm > 1e-9: basis.append({M: scal(v[M], 1 / nrm) for M in v})
            for al, b in enumerate(basis): new[(J, al)] = b
        states[n + 1] = new
    return states

def Uk(j, k, q, v):  # U^k_q = sum (k q j m | j m') a+_{m'} a_m
    out = {}
    for m in range(-j, j + 1, 2):
        mp = m + q
        if abs(mp) > j: continue
        c = cg(k, q, j, m, j, mp)
        if c: out = add(out, scal(cre(mp, ann(m, v)), c))
    return out

def kappaL(k, j, z0, zp, z):  # IsRecL with e := k, x := j, y := z0, x' := j, z0 := z', z := z (unitary CG)
    for mk in range(-k, k + 1, 2):
        for Mp in range(-zp, zp + 1, 2):
            M = mk + Mp
            rhs = cg(k, mk, zp, Mp, z, M)
            if abs(rhs) < 1e-6: continue
            lhs = 0.0
            for m1 in range(-j, j + 1, 2):
                M0 = Mp - m1
                if abs(M0) > z0: continue
                m = mk + m1
                lhs += cg(j, m1, z0, M0, zp, Mp) * cg(k, mk, j, m1, j, m) * cg(j, m, z0, M0, z, M)
            return lhs / rhs
    return None

worst = 0.0; cnt = bad = bad_k = bad_ksix = ctrl_sign = ctrl_one = ctrl_six = 0
for j, nmax in [(3, 4), (5, 3), (7, 3)]:
    st = csfs(j, nmax)
    for n1 in range(1, nmax + 1):       # n + 1 electrons
        P, Ch = st[n1 - 1], st[n1]
        # cfp of create (c) and of split (a), at M = top of the child
        def c_cre(zt, par):
            (z, _), (z0, _) = zt, par
            M = z
            v = {}
            for m in range(-j, j + 1, 2):
                M0 = M - m
                if abs(M0) > z0: continue
                cc = cg(j, m, z0, M0, z, M)
                if cc: v = add(v, scal(cre(m, P[par][M0]), cc))
            return dot(Ch[zt][M], v)
        def a_spl(par, zs):
            (z0, _), (zp, _) = par, zs
            M = zp
            s = 0.0
            for m in range(-j, j + 1, 2):
                M0 = M - m
                if abs(M0) > z0: continue
                s += cg(j, m, z0, M0, zp, M) * dot(P[par][M0], ann(m, Ch[zs][M]))
            return s
        for k in range(0, 2 * j + 1, 2):
            for (zt, zs) in itertools.product(Ch, Ch):
                z, zp = zt[0], zs[0]
                if not tri(k, zp, z): continue
                kap = {z0: kappaL(k, j, z0, zp, z) for (z0, _) in P}
                for z0, kv in kap.items():
                    if kv is None: continue
                    pred = (-1) ** ((k + j + z0 + z) // 2) * sqrt((j + 1) * (zp + 1)) * sixj(k, j, j, z0, z, zp)
                    bad_k += abs(kv - pred) > 1e-9
                    ctrl_six += abs(kv - sqrt((j + 1) * (zp + 1)) * sixj(k, j, j, z0, z, zp)) > 1e-9
                def rhs(sign=True, one=False):
                    s = 0.0
                    for idx, par in enumerate(P):
                        if one and idx > 0: break
                        z0 = par[0]
                        if not (tri(j, z0, z) and tri(j, z0, zp)): continue
                        kv = kap[z0] if sign else abs(kap[z0])
                        s += c_cre(zt, par) * kv * a_spl(par, zs)
                    return s
                r = rhs()
                for M in range(-z, z + 1, 2):
                    lhs = 0.0
                    for q in range(-k, k + 1, 2):
                        Mp = M - q
                        if abs(Mp) > zp: continue
                        cc = cg(k, q, zp, Mp, z, M)
                        if cc: lhs += cc * dot(Ch[zt][M], Uk(j, k, q, Ch[zs][Mp]))
                    d = abs(lhs - r); worst = max(worst, d); cnt += 1; bad += d > 1e-9
                ctrl_sign += abs(rhs(sign=False) - r) > 1e-9
                ctrl_one += abs(rhs(one=True) - r) > 1e-9
print(f"oneBodyT_reduced: cases {cnt}, bad {bad}, max diff {worst:.1e}")
print(f"kappa_L = (-1)^((k+j+z0+z)/2) sqrt((j+1)(z'+1)) {{k j j; z0 z z'}}: bad {bad_k}")
print(f"controls (must be > 0): kappa_L without sign {ctrl_sign}, one parent only {ctrl_one}, 6j without sign {ctrl_six}")

# ---- twoBodyT_pair: sum_{i != j} h(i) k(j) coupled to K = ((sum h)(sum k))^K - sum (h k)^K
random.seed(1)
def onebody_mat(j, k, q):  # matrix <m'| u^k_q |m>
    return {(mp, m): cg(k, q, j, m, j, mp) for m in range(-j, j + 1, 2) for mp in range(-j, j + 1, 2)
            if mp == m + q and cg(k, q, j, m, j, mp)}
def apply1(mat, v):
    out = {}
    for (mp, m), c in mat.items(): out = add(out, scal(cre(mp, ann(m, v)), c))
    return out
def apply2(h, kk, v):  # sum_{i != j} h(i) k(j) = sum h_{ba} k_{dc} a+_b a+_d a_c a_a
    out = {}
    for (b, a), ch in h.items():
        for (d, c), ck in kk.items():
            out = add(out, scal(cre(b, cre(d, ann(c, ann(a, v)))), ch * ck))
    return out
pair_bad = pair_cnt = 0
for j, n in [(3, 2), (3, 3), (5, 3), (7, 2)]:
    dets = [tuple(c) for c in itertools.combinations(range(-j, j + 1, 2), n)]
    v = {d: random.uniform(-1, 1) for d in dets}
    for k1, k2 in [(2, 2), (2, 4), (4, 2), (0, 2)]:
        if k1 > 2 * j or k2 > 2 * j: continue
        for K in range(abs(k1 - k2), k1 + k2 + 1, 2):
            for Q in range(-K, K + 1, 2):
                lhs, r1, r2 = {}, {}, {}
                for q1 in range(-k1, k1 + 1, 2):
                    q2 = Q - q1
                    if abs(q2) > k2: continue
                    cc = cg(k1, q1, k2, q2, K, Q)
                    if not cc: continue
                    h, kk = onebody_mat(j, k1, q1), onebody_mat(j, k2, q2)
                    lhs = add(lhs, scal(apply2(h, kk, v), cc))
                    r1 = add(r1, scal(apply1(h, apply1(kk, v)), cc))
                    hk = {}
                    for (b, a), ch in h.items():
                        for (d, c), ck in kk.items():
                            if a == d: hk[(b, c)] = hk.get((b, c), 0.0) + ch * ck
                    r2 = add(r2, scal(apply1(hk, v), cc))
                diff = add(lhs, add(r1, r2, -1.0), -1.0)
                pair_cnt += 1; pair_bad += max([abs(x) for x in diff.values()] + [0.0]) > 1e-9
print(f"twoBodyT_pair: cases {pair_cnt}, bad {pair_bad}")

ok = bad == 0 and bad_k == 0 and pair_bad == 0 and ctrl_sign > 0 and ctrl_one > 0 and ctrl_six > 0 and cnt > 0
print("all checks passed" if ok else "FAILED")
sys.exit(0 if ok else 1)
