# Howe duality of the shell (LeanFS stages 180-183: `HoweLef`, `HoweQ`, `HoweGrp`, `HoweComm`), standard library
# only, exact arithmetic modulo the prime P = 2^61 - 1. The shell: N = 2 Omega orbitals e_i, an antisymmetric
# nondegenerate form beta (matrix B), the dual basis b*_i with beta(b*_i, e_j) = delta_ij, the exterior algebra on the
# monomials e_S (S a set of indices, a bit mask), L x = sum_i e_i ^ b*_i ^ x, Lambda x = sum_j i(e_j) i(b*_j) x with
# i(w) the contraction by beta(w, .) (`Lp`, `Lambda p`, `iw`).
# 1. d shell (N = 10), random beta: Lambda L - L Lambda = 4n - 2N on every monomial (`quasispin`); the sl2 triple
#    e = L/2, f = -Lambda/2, h = n - Omega (`qsTrip`).
# 2. for j >= 1, L^j is injective on wedge^m iff m + j <= Omega (`Lpow_inj`, and sharp); hard Lefschetz: L^(Omega - n) :
#    wedge^n -> wedge^(N - n) is bijective (`hard_lefschetz`); Lambda : wedge^m -> wedge^(m-2) is onto for m <= Omega
#    and injective above (`ΛR_surj`, `prim_zero`), so dim P_m = C(N, m) - C(N, m - 2) (`finrank_primS`).
# 3. Each wedge^n is spanned by L^k P_m with m + 2k = n, k <= Omega - m, and these are independent
#    (`howeΦ_bijective`).
# 4. Psi(p (x) x^(d-k) y^k) = L^k p / (2^k d!/(d-k)!): e raises k with d - k, f lowers it with k, for random
#    primitive p (`howeΨ_hom`); P_(2d)(k) C(d, k) = (2^k d!/(d-k)!)^2 (`ladP_choose`, `fst_eq_Ψ`).
# 5. A random symplectic g (product of transvections) on the exterior algebra (minors) commutes with L and Lambda
#    (`Lp_map`, `Λp_map`, so with SU(2)_Q: `qsGrp_comm`).
# 6. f shell (N = 14), standard symplectic beta, in the blocks of the torus weights: 2. and 3. again.
# 7. The commutant of {L, Lambda} (degree preserving, `mem_of_qsH`) has dimension sum_m (dim P_m)^2 for N = 4, 6
#    (`qs_commutant`).
# Controls: a wrong dual basis breaks 1 and 7; a non-symplectic g breaks 5.
# Usage: python3 check_howe.py
import itertools
import random
from math import comb, factorial

P = 2 ** 61 - 1
random.seed(180)
results = []


def ok(name, cond, info=''):
    results.append(cond)
    print(('ok   ' if cond else 'FAIL ') + name + ('  ' + info if info else ''))


def inv(a):
    return pow(a % P, P - 2, P)


def mat_inv(M):
    n = len(M)
    A = [[x % P for x in row] + [int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        r = next(r for r in range(c, n) if A[r][c])
        A[c], A[r] = A[r], A[c]
        iv = inv(A[c][c])
        A[c] = [x * iv % P for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % P for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def rank(rows):
    """Rank of a list of sparse vectors (dicts)."""
    piv = {}
    r = 0
    for v in rows:
        v = {k: x % P for k, x in v.items() if x % P}
        while v:
            k = min(v)
            if k not in piv:
                iv = inv(v[k])
                piv[k] = {kk: x * iv % P for kk, x in v.items()}
                r += 1
                break
            f = v[k]
            for kk, x in piv[k].items():
                v[kk] = (v.get(kk, 0) - f * x) % P
                if not v[kk]:
                    del v[kk]
    return r


def kernel(vecs):
    """Basis of {c : sum c_i vecs_i = 0}, vecs sparse; returned as sparse combinations of the vecs."""
    piv = {}
    ker = []
    for i, v in enumerate(vecs):
        v = {k: x % P for k, x in v.items() if x % P}
        comb_ = {i: 1}
        while v:
            k = min(v)
            if k not in piv:
                iv = inv(v[k])
                piv[k] = ({kk: x * iv % P for kk, x in v.items()}, {kk: x * iv % P for kk, x in comb_.items()})
                break
            f = v[k]
            pv, pc = piv[k]
            for kk, x in pv.items():
                v[kk] = (v.get(kk, 0) - f * x) % P
                if not v[kk]:
                    del v[kk]
            for kk, x in pc.items():
                comb_[kk] = (comb_.get(kk, 0) - f * x) % P
        if not v:
            ker.append(comb_)
    return ker


def add(x, y, c=1):
    z = dict(x)
    for k, v in y.items():
        z[k] = (z.get(k, 0) + c * v) % P
        if not z[k]:
            del z[k]
    return z


def wedge(i, x):
    """e_i ^ x."""
    out = {}
    for S, c in x.items():
        if not S >> i & 1:
            s = -1 if bin(S & ((1 << i) - 1)).count('1') % 2 else 1
            out[S | 1 << i] = (out.get(S | 1 << i, 0) + s * c) % P
    return {k: v for k, v in out.items() if v}


def contract(phi, x):
    """i(phi) x for the linear form phi (list)."""
    out = {}
    for S, c in x.items():
        r = 0
        for j in range(len(phi)):
            if S >> j & 1:
                if phi[j]:
                    T = S & ~(1 << j)
                    out[T] = (out.get(T, 0) + (-1) ** r * phi[j] * c) % P
                r += 1
    return {k: v for k, v in out.items() if v}


class Shell:
    def __init__(self, B, bs=None):
        self.N = N = len(B)
        self.B = B
        if bs is None:  # beta(b*_i, e_j) = delta: b*_i^T B = e_i^T
            Bi = mat_inv([[B[a][b] for a in range(N)] for b in range(N)])
            bs = [[Bi[a][i] for a in range(N)] for i in range(N)]
        self.bs = bs
        self.form = lambda w: [sum(w[a] * B[a][k] for a in range(N)) % P for k in range(N)]
        self.fe = [self.form([int(a == j) for a in range(N)]) for j in range(N)]
        self.fb = [self.form(bs[j]) for j in range(N)]

    def wv(self, v, x):
        out = {}
        for a, c in enumerate(v):
            if c:
                out = add(out, wedge(a, x), c)
        return out

    def L(self, x):
        out = {}
        for i in range(self.N):
            out = add(out, wedge(i, self.wv(self.bs[i], x)))
        return out

    def Lam(self, x):
        out = {}
        for j in range(self.N):
            out = add(out, contract(self.fe[j], contract(self.fb[j], x)))
        return out

    def Lpow(self, k, x):
        for _ in range(k):
            x = self.L(x)
        return x


def monos(N, n):
    return [sum(1 << i for i in c) for c in itertools.combinations(range(N), n)]


def random_beta(N):
    while True:
        B = [[0] * N for _ in range(N)]
        for a in range(N):
            for b in range(a + 1, N):
                B[a][b] = random.randrange(-3, 4)
                B[b][a] = -B[a][b]
        try:
            mat_inv(B)
            return B
        except StopIteration:
            pass


def std_beta(N):
    B = [[0] * N for _ in range(N)]
    for a in range(N // 2):
        B[2 * a][2 * a + 1], B[2 * a + 1][2 * a] = 1, -1
    return B


def prims(sh, n, basis):
    """A basis of P_n (inside the span of the monomials `basis`)."""
    return [sum_comb(k, basis) for k in kernel([sh.Lam({S: 1}) for S in basis])]


def sum_comb(comb_, basis):
    out = {}
    for i, c in comb_.items():
        out = add(out, {basis[i]: 1}, c)
    return out


def check_dims(sh, tag, blocks=None, key=lambda S: 0):
    N, Om = sh.N, sh.N // 2
    blocks = blocks or (lambda n: [monos(N, n)])
    bad_inj = 0
    for m in range(N + 1):
        for j in range(N + 1):
            if m + 2 * j > N:
                continue
            r = sum(rank([sh.Lpow(j, {S: 1}) for S in bl]) for bl in blocks(m))
            if (r == comb(N, m)) != (j == 0 or m + j <= Om):
                bad_inj += 1
    ok(f'{tag}: for j >= 1, L^j injective on wedge^m iff m + j <= Omega (all m, j)', bad_inj == 0)
    hl = all(sum(rank([sh.Lpow(Om - n, {S: 1}) for S in bl]) for bl in blocks(n)) == comb(N, n)
             for n in range(Om + 1))
    ok(f'{tag}: hard Lefschetz L^(Omega - n) : wedge^n = wedge^(N - n), n <= Omega', hl)
    dimP = {}
    bad = 0
    for m in range(N + 1):
        r = sum(rank([sh.Lam({S: 1}) for S in bl]) for bl in blocks(m))
        dimP[m] = comb(N, m) - r
        want = comb(N, m) - (comb(N, m - 2) if m >= 2 else 0) if m <= Om else 0
        bad += dimP[m] != want
    ok(f'{tag}: dim P_m = C(N, m) - C(N, m - 2), none above half', bad == 0,
       'dim P_m: ' + ' '.join(str(dimP[m]) for m in range(Om + 1)))
    pr = {m: [p for bl in blocks(m) for p in prims(sh, m, bl)] for m in range(Om + 1)}
    bad = 0
    for n in range(N + 1):
        groups = {}
        cnt = 0
        for k in range(n // 2 + 1):
            m = n - 2 * k
            if m > Om or k > Om - m:
                continue
            for p in pr[m]:
                v = sh.Lpow(k, p)
                cnt += 1
                if v:
                    groups.setdefault(key(min(v)), []).append(v)
        r = sum(rank(vs) for vs in groups.values())
        bad += not (r == cnt == comb(N, n))
    ok(f'{tag}: wedge^n = sum of L^k P_m, m + 2k = n, k <= Omega - m, independent (all n)', bad == 0)
    return dimP


# 1. d shell
N = 10
Om = N // 2
sh = Shell(random_beta(N))
bad = 0
for n in range(N + 1):
    for S in monos(N, n):
        x = {S: 1}
        lhs = add(sh.Lam(sh.L(x)), sh.L(sh.Lam(x)), -1)
        bad += lhs != {k: (4 * n - 2 * N) * v % P for k, v in x.items() if (4 * n - 2 * N) % P}
ok('d shell: Lambda L - L Lambda = 4n - 2N on all 1024 monomials (so [e, f] = h = n - Omega)', bad == 0)
bsw = [list(r) for r in sh.bs]
bsw[0] = [2 * c for c in bsw[0]]
shw = Shell(sh.B, bsw)
x = {monos(N, 3)[5]: 1}
ok('control: with b*_0 doubled the quasispin relation fails',
   add(shw.Lam(shw.L(x)), shw.L(shw.Lam(x)), -1) != {k: (12 - 2 * N) * v % P for k, v in x.items()})
# 2., 3.
dimP = check_dims(sh, 'd shell')
# 4. Psi on random primitive states
bad = 0
for m in range(Om + 1):
    d = Om - m
    ps = prims(sh, m, monos(N, m))
    p = {}
    for q in ps:
        p = add(p, q, random.randrange(1, 100))
    cc = [2 ** k * factorial(d) // factorial(d - k) for k in range(d + 1)]
    psi = [{S: c * inv(cc[k]) % P for S, c in sh.Lpow(k, p).items()} for k in range(d + 2)]
    for k in range(d + 1):
        e_ = {S: c * inv(2) % P for S, c in sh.L(psi[k]).items()}
        f_ = {S: -c * inv(2) % P for S, c in sh.Lam(psi[k]).items()}
        want_e = {S: (d - k) * c % P for S, c in psi[k + 1].items()} if k < d else {}
        want_f = {S: k * c % P for S, c in psi[k - 1].items()} if k > 0 else {}
        bad += (add(e_, want_e, -1) != {}) + (add(f_, want_f, -1) != {})
ok('d shell: e Psi(p x^(d-k) y^k) = (d - k) Psi(.. k+1), f = k Psi(.. k-1), random p in P_m', bad == 0)
ok('P_(2d)(k) C(d, k) = (2^k d!/(d-k)!)^2, d <= 20',
   all(eval_ladP * comb(d, k) == (2 ** k * factorial(d) // factorial(d - k)) ** 2
       for d in range(21) for k in range(d + 1)
       for eval_ladP in [__import__('math').prod(2 * (j + 1) * (2 * d - 2 * j) for j in range(k))]))


# 5. symplectic g
def wedge_map(g, x):
    out = {}
    for S, c in x.items():
        y = {0: c}
        for i in reversed([i for i in range(N) if S >> i & 1]):
            y = sh.wv([g[a][i] for a in range(N)], y)
        out = add(out, y)
    return out


def transvection(v, c):
    fv = sh.form(v)
    return [[(int(a == b) + c * fv[b] * v[a]) % P for b in range(N)] for a in range(N)]


def mul(A, Bm):
    return [[sum(A[i][k] * Bm[k][j] for k in range(N)) % P for j in range(N)] for i in range(N)]


g = [[int(a == b) for b in range(N)] for a in range(N)]
for _ in range(4):
    g = mul(g, transvection([random.randrange(-2, 3) for _ in range(N)], random.randrange(1, 5)))
ok('g preserves beta', all((sum(g[a][i] * sh.B[a][b] * g[b][j] for a in range(N) for b in range(N)) - sh.B[i][j]) % P
                           == 0 for i in range(N) for j in range(N)))
tests = [{S: 1} for n in range(N + 1) for S in random.sample(monos(N, n), min(3, comb(N, n)))]
ok('d shell: wedge(g) commutes with L and Lambda (so with SU(2)_Q)',
   all(wedge_map(g, sh.L(t)) == sh.L(wedge_map(g, t)) and wedge_map(g, sh.Lam(t)) == sh.Lam(wedge_map(g, t))
       for t in tests))
g2 = [[random.randrange(-2, 3) for _ in range(N)] for _ in range(N)]
ok('control: a random non-symplectic g does not commute with L',
   any(wedge_map(g2, sh.L(t)) != sh.L(wedge_map(g2, t)) for t in tests))

# 6. f shell in the torus blocks (standard beta: pairs (2a, 2a+1))
shf = Shell(std_beta(14))


def torus_blocks(N_):
    def blocks(n):
        out = {}
        for S in monos(N_, n):
            w = tuple((S >> 2 * a & 1) - (S >> (2 * a + 1) & 1) for a in range(N_ // 2))
            out.setdefault(w, []).append(S)
        return list(out.values())
    return blocks


check_dims(shf, 'f shell', torus_blocks(14), lambda S: tuple((S >> 2 * a & 1) - (S >> (2 * a + 1) & 1) for a in range(7)))


# 7. the commutant, degree by degree
def commutant_dim(sh_):
    N_ = sh_.N
    idx = {}
    for n in range(N_ + 1):
        for a in monos(N_, n):
            for b in monos(N_, n):
                idx[(a, b)] = len(idx)  # T[a][b]: coefficient of e_a in T e_b
    rows = []
    for op in (sh_.L, sh_.Lam):
        for n in range(N_ + 1):
            for b in monos(N_, n):
                ob = op({b: 1})
                deg = bin(next(iter(ob))).count('1') if ob else None
                if deg is None:
                    continue
                for a in monos(N_, deg):  # (T op - op T) e_b at e_a
                    row = {}
                    for s, c in ob.items():
                        row[idx[(a, s)]] = (row.get(idx[(a, s)], 0) + c) % P
                    for s in monos(N_, n):
                        c = op({s: 1}).get(a, 0)
                        if c:
                            row[idx[(s, b)]] = (row.get(idx[(s, b)], 0) - c) % P
                    rows.append({k: v for k, v in row.items() if v})
    return len(idx) - rank(rows)


for Nc in (4, 6):
    shc = Shell(random_beta(Nc))
    Omc = Nc // 2
    want = sum((comb(Nc, m) - (comb(Nc, m - 2) if m >= 2 else 0)) ** 2 for m in range(Omc + 1))
    got = commutant_dim(shc)
    ok(f'N = {Nc}: dim of the commutant of L, Lambda = sum (dim P_m)^2 = {want}', got == want, f'got {got}')
shc = Shell(random_beta(4))
bsc = [list(r) for r in shc.bs]
bsc[0] = [2 * c for c in bsc[0]]
got = commutant_dim(Shell(shc.B, bsc))
ok('control: with b*_0 doubled (N = 4) the commutant is not sum (dim P_m)^2', got != 42, f'got {got}')

print('all checks passed' if all(results) else 'SOME CHECKS FAILED')
