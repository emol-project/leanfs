"""hexpr's CSFs against the Lean construction (`HexprOrb`, `HexprCsf`), in the basis of Slater determinants.

hexpr builds a CSF one spatial orbital at a time, the new orbital on the left,
Phi_k = sum <f m, S' M' | S M> f_m ^ Phi_(k-1),M' (Condon-Shortley), with the orbital states 1, a+_m, a+_alpha a+_beta.
The Lean construction is: the orbital conventions DOrb (the same states), the coupling `coup.b = mu * CG` (the right
inverse of `coup.a = CG / mu`, `coupA_std`), each CSF divided by sqrt(nuJ * nuOrb) (`stepN`), and the physical
factor sqrt((2S+1)/2^n) (`phys`). Checked for all CSFs of up to four orbitals and all M: the two agree exactly, and
the CSFs are orthonormal in the determinant basis (`phys_orthonormal`, `phys_orthogonal`).
Controls that must fail: the coupling in the other order (old orbitals first), and nuOrb = 1 for two electrons.
Standard library only.
"""
import itertools
import sys
from math import factorial as fa, sqrt


def cg(j1, m1, j2, m2, J, M):  # <j1 m1 j2 m2|J M>, doubled values, Racah's formula (Condon-Shortley)
    if m1 + m2 != M or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return 0.0
    if (j1 + j2 + J) % 2 or J > j1 + j2 or J < abs(j1 - j2): return 0.0
    pre = sqrt((J + 1) * fa((j1 + j2 - J)//2) * fa((j1 - j2 + J)//2) * fa((-j1 + j2 + J)//2) / fa((j1 + j2 + J)//2 + 1))
    pre *= sqrt(fa((j1+m1)//2) * fa((j1-m1)//2) * fa((j2+m2)//2) * fa((j2-m2)//2) * fa((J+M)//2) * fa((J-M)//2))
    s = 0.0
    for z in range(0, j1 + j2 + J + 1):
        d = [z, (j1 + j2 - J)//2 - z, (j1 - m1)//2 - z, (j2 + m2)//2 - z, (J - j2 + m1)//2 + z, (J - j1 - m2)//2 + z]
        if min(d) < 0: continue
        den = 1
        for x in d: den *= fa(x)
        s += (-1) ** z / den
    return pre * s


def kf(n1, n2, p): return fa(n1 + n2 - 2*p) * fa(p) / (fa(n1) * fa(n2))
def normK(n1, n2, p): return fa(n1) * fa(n2) * fa(n1 + n2 - p + 1) / (fa(p) * fa(n1 - p) * fa(n2 - p) * fa(n1 + n2 - 2*p) * (n1 + n2 - 2*p + 1))
def mu(n1, n2, p): return kf(n1, n2, p) * sqrt(normK(n1, n2, p))
def nuJ(m, J0, J):  # `Nu.nuJ` for the label p = (m + J0 - J)/2
    p = (m + J0 - J) // 2
    return fa(J) * fa(p) * fa(m + J0 - p + 1) / (fa(m + 1) * fa(J0 + 1) * fa(m - p) * fa(J0 - p))


def wedge(a, b):
    """Wedge of two vectors {tuple of spin-orbitals: coefficient}; a first, then sorted with the sign."""
    out = {}
    for da, ca in a.items():
        for db, cb in b.items():
            d = da + db
            if len(set(d)) < len(d): continue
            perm = sorted(range(len(d)), key=lambda i: d[i])
            sgn = 1
            seen = [False] * len(d)
            for i in range(len(d)):  # parity of the permutation by cycles
                if not seen[i]:
                    j, L = i, 0
                    while not seen[j]: seen[j] = True; j = perm[j]; L += 1
                    sgn *= (-1) ** (L - 1)
            key = tuple(sorted(d))
            out[key] = out.get(key, 0.0) + sgn * ca * cb
    return out


def add(a, b, c=1.0):
    out = dict(a)
    for k, v in b.items(): out[k] = out.get(k, 0.0) + c * v
    return out


def scal(c, a): return {k: c * v for k, v in a.items()}


def orbital(k, occ):  # (2S, nuOrb, {M: state}) for 0, 1, 2 electrons in orbital k; q = 0 is alpha (x), 1 is beta (y)
    if occ == 0: return 0, 1.0, {0: {(): 1.0}}
    if occ == 1: return 1, 1.0, {1: {((k, 0),): 1.0}, -1: {((k, 1),): 1.0}}
    return 0, 0.25, {0: {((k, 0), (k, 1)): 1.0}}


def build(occs, spins, swap=False, nu_double=0.25):
    """The CSF of orbitals 1..N (occs, intermediate doubled spins), by hexpr's recipe and by Lean's; dicts M -> vector."""
    n = occs[0]
    S, nuo, st = orbital(1, occs[0])
    if spins[0] != S: return None
    nuo = nu_double if occs[0] == 2 else nuo
    hx = dict(st)                                                         # hexpr: the orbital state itself
    lean_b = {M: scal(1 / sqrt(nuo), v) for M, v in st.items()}           # DOrbN.b, Lean-orthonormal
    for k in range(2, len(occs) + 1):
        x, nuo, f = orbital(k, occs[k - 1])
        nuo = nu_double if occs[k - 1] == 2 else nuo
        y, z = S, spins[k - 1]
        if z > x + y or z < abs(x - y) or (x + y + z) % 2: return None
        hx2, lb2 = {}, {}
        for M in range(-z, z + 1, 2):
            h, l = {}, {}
            for m in f:
                for Mp in hx:
                    c = cg(y, Mp, x, m, z, M) if swap else cg(x, m, y, Mp, z, M)
                    if c == 0: continue
                    h = add(h, wedge(f[m], hx[Mp]), c)
                    l = add(l, wedge(f[m], lean_b[Mp]), mu(x, y, (x + y - z)//2) * cg(x, m, y, Mp, z, M))
            hx2[M] = h
            lb2[M] = scal(1 / sqrt(nuJ(x, y, z) * nuo), l)                 # stepN.b
        n += occs[k - 1]
        hx, lean_b, S = hx2, lb2, z
    lean = {M: scal(sqrt((S + 1) / 2 ** n), v) for M, v in lean_b.items()}  # phys
    return S, n, hx, lean


def dot(a, b): return sum(v * b.get(k, 0.0) for k, v in a.items())


def run(N, swap=False, nu_double=0.25):
    csfs, dev = [], 0.0
    for occs in itertools.product(range(3), repeat=N):
        for spins in itertools.product(range(0, N + 1), repeat=N):
            r = build(list(occs), list(spins), swap, nu_double)
            if r is None: continue
            S, n, hx, lean = r
            for M in hx:
                dev = max(dev, max([abs(hx[M].get(d, 0.0) - lean[M].get(d, 0.0)) for d in set(hx[M]) | set(lean[M])] + [0]))
            csfs.append((occs, spins, S, n, lean))
    on = 0.0  # orthonormality of all CSFs with the same n, S, M
    for i, a in enumerate(csfs):
        for b in csfs[i:]:
            if a[3] != b[3]: continue
            for M in a[4]:
                if M not in b[4]: continue
                want = 1.0 if (a[0], a[1]) == (b[0], b[1]) else 0.0
                on = max(on, abs(dot(a[4][M], b[4][M]) - want))
    return len(csfs), dev, on


def coupling_inverse():  # coup.a = CG/mu and coup.b = mu*CG: a b = 1 on every channel (for the spins used here)
    worst = 0.0
    for x in range(0, 2):
        for y in range(0, 5):
            for z in range(abs(x - y), x + y + 1, 2):
                p = (x + y - z) // 2
                for M in range(-z, z + 1, 2):
                    for Mq in range(-z, z + 1, 2):
                        s = sum(cg(x, m, y, Mp, z, Mq) / mu(x, y, p) * mu(x, y, p) * cg(x, m, y, Mp, z, M)
                                for m in range(-x, x + 1, 2) for Mp in range(-y, y + 1, 2))
                        worst = max(worst, abs(s - (1.0 if M == Mq else 0.0)))
    return worst


fail = 0
w = coupling_inverse()
print('coup.a coup.b = 1 (CG / mu times mu CG): max deviation %.1e' % w)
fail += w > 1e-12
for N in (1, 2, 3, 4):
    c, dev, on = run(N)
    print('%d orbitals: %4d CSFs, hexpr vs Lean max deviation %.1e, orthonormality %.1e' % (N, c, dev, on))
    fail += dev > 1e-12 or on > 1e-12
for name, kw in (('coupling in the other order', dict(swap=True)), ('nuOrb = 1 for two electrons', dict(nu_double=1.0))):
    _, dev, _ = run(3, **kw)
    ok = dev > 1e-6
    print('control (%s): deviation %.2f -> %s' % (name, dev, 'fails as it should' if ok else 'DID NOT FAIL'))
    fail += not ok
print('all agree' if not fail else 'FAIL')
sys.exit(1 if fail else 0)
