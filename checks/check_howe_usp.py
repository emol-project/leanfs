# The compact form USp of the symplectic group (LeanFS stage 211, `HoweUSp`), standard library only, complex floats.
# A Darboux basis e_i (index i), f_i (index Omega + i), beta(e_i, f_j) = delta_ij; time reversal t u = J conj(u),
# J e_i = f_i, J f_i = -e_i (t^2 = -1, beta(t u, t w) = conj beta(u, w)). The exterior algebra on bit masks; c(k)
# creates orbital k, d(k) removes it (derivative from the left).
# 1. For a with c = beta(a, t a) != 0 (c is real) and b = t a / c, the pair element
#    g_lam u = u - (lam - 1) beta(b, u) a + (conj(lam) - 1) beta(a, u) b, |lam| = 1, preserves beta and commutes with t
#    (`pairL_pres`, `pairL_tr`); control: lam = 2 does not preserve beta, and with t without the conjugation the
#    element does not commute with t.
# 2. wedge(1 + mu P) = 1 + mu N for P m = -beta(w, m) a and N x = -a ^ i_w x (`map_rk1`), and
#    wedge(g_i) - wedge(g_-i) = -2i D_{a,b}, D_{u,w} = a+_u i_w + a+_w i_u (`map_pairL_sub`); control: +2i.
# 3. beta(a, t a) for a = e_i + e_j, e_i + i e_j, e_i + f_j, e_i + i f_j is 2 + 2 delta_ij, 2, 2, 2 (nonzero), and the
#    D_{a, t a} of these and of a = e_i span an operator space of dimension dim sp = Omega (2 Omega + 1)
#    (`usp_dpInv`): so a USp-invariant subspace is invariant under sp, and `check_howe_sp.py` (4) applies.
# 4. Omega = 2: the commutant of the D_{a, t a} (random a, number preserving maps) has dimension the number of pairs
#    (n, m), m = n, n - 2, ... >= 0, m <= N - n: the P_m stay irreducible and pairwise non-isomorphic under USp
#    (`irr_primS_usp`); control: the torus alone (a = e_i) has a larger commutant.
# Usage: python3 check_howe_usp.py
import cmath
import random

random.seed(211)
results = []


def ok(name, cond, info=''):
    results.append(bool(cond))
    print(('ok   ' if cond else 'FAIL ') + name + ('  ' + info if info else ''))


def rank(rows, tol=1e-8):
    rows = [list(r) for r in rows]
    r = 0
    ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = max(range(r, len(rows)), key=lambda i: abs(rows[i][col]), default=None)
        if piv is None or abs(rows[piv][col]) < tol:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        p = rows[r]
        inv = 1 / p[col]
        for i in range(r + 1, len(rows)):
            f = rows[i][col] * inv
            if f != 0:
                ri = rows[i]
                for j in range(col, ncol):
                    ri[j] -= f * p[j]
        r += 1
        if r == len(rows):
            break
    return r


def maxdev(A, B):
    return max(abs(x - y) for ra, rb in zip(A, B) for x, y in zip(ra, rb))


class Shell:
    def __init__(self, O):
        self.O, self.N = O, 2 * O
        self.dim = 2 ** self.N

    def beta(self, u, w):
        O = self.O
        return sum(u[i] * w[O + i] - u[O + i] * w[i] for i in range(O))

    def t(self, u):
        O = self.O
        return [-u[O + i].conjugate() for i in range(O)] + [u[i].conjugate() for i in range(O)]

    def betarow(self, w):
        # the coefficients of beta(w, .)
        O = self.O
        return [-w[O + i] for i in range(O)] + [w[i] for i in range(O)]

    def cre(self, k, x):
        y = [0j] * self.dim
        for S, c in enumerate(x):
            if c and not (S >> k) & 1:
                y[S | (1 << k)] += (-1) ** bin(S & ((1 << k) - 1)).count('1') * c
        return y

    def ann(self, k, x):
        y = [0j] * self.dim
        for S, c in enumerate(x):
            if c and (S >> k) & 1:
                y[S ^ (1 << k)] += (-1) ** bin(S & ((1 << k) - 1)).count('1') * c
        return y

    def iota(self, v, x):
        y = [0j] * self.dim
        for k in range(self.N):
            if v[k]:
                z = self.cre(k, x)
                y = [a + v[k] * b for a, b in zip(y, z)]
        return y

    def iw(self, w, x):
        bw = self.betarow(w)
        y = [0j] * self.dim
        for k in range(self.N):
            if bw[k]:
                z = self.ann(k, x)
                y = [a + bw[k] * b for a, b in zip(y, z)]
        return y

    def dpair(self, u, w, x):
        p = self.iota(u, self.iw(w, x))
        q = self.iota(w, self.iw(u, x))
        return [a + b for a, b in zip(p, q)]

    def unit(self, S):
        x = [0j] * self.dim
        x[S] = 1
        return x

    def matrix(self, op):
        cols = [op(self.unit(S)) for S in range(self.dim)]
        return [[cols[S][R] for S in range(self.dim)] for R in range(self.dim)]

    def wedge(self, g):
        # g as a list of rows; column k is the image of basis vector k
        cols = [[g[r][k] for r in range(self.N)] for k in range(self.N)]
        M = []
        for S in range(self.dim):
            x = self.unit(0)
            for k in reversed([k for k in range(self.N) if (S >> k) & 1]):
                x = self.iota(cols[k], x)
            M.append(x)
        return [[M[S][R] for S in range(self.dim)] for R in range(self.dim)]


def rvec(n):
    return [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]


def pairG(sh, a, lam):
    c = sh.beta(a, sh.t(a))
    b = [x / c for x in sh.t(a)]
    ba, aa = sh.betarow(b), sh.betarow(a)
    N = sh.N
    g = [[(1 if r == k else 0) - (lam - 1) * a[r] * ba[k] + (lam.conjugate() - 1) * b[r] * aa[k] for k in range(N)]
         for r in range(N)]
    return g, c, b


def g_pres(sh, g):
    N = sh.N
    E = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    cols = [[g[r][k] for r in range(N)] for k in range(N)]
    return max(abs(sh.beta(cols[i], cols[j]) - sh.beta(E[i], E[j])) for i in range(N) for j in range(N))


def g_tr(sh, g, conj=True):
    N = sh.N
    dev = 0
    for k in range(N):
        u = [complex(1 if r == k else 0) * (1 + 0.5j) for r in range(N)]
        gu = [sum(g[r][s] * u[s] for s in range(N)) for r in range(N)]
        tu = sh.t(u) if conj else sh.t([x.conjugate() for x in u])
        tgu = sh.t(gu) if conj else sh.t([x.conjugate() for x in gu])
        gtu = [sum(g[r][s] * tu[s] for s in range(N)) for r in range(N)]
        dev = max(dev, max(abs(x - y) for x, y in zip(gtu, tgu)))
    return dev


for O in (2, 3):
    sh = Shell(O)
    N = sh.N
    # 1.
    devs, imc = [], []
    for _ in range(3):
        a = rvec(N)
        for lam in (1j, -1j, cmath.exp(1j * random.uniform(0, 2 * cmath.pi))):
            g, c, b = pairG(sh, a, lam)
            imc.append(abs(c.imag))
            devs += [g_pres(sh, g), g_tr(sh, g)]
    ok(f'Omega = {O}: pair elements preserve beta and commute with t', max(devs) < 1e-12 and max(imc) < 1e-12,
       f'dev {max(devs):.1e}, Im beta(a, t a) {max(imc):.1e}')
    a = rvec(N)
    g2, _, _ = pairG(sh, a, 2 + 0j)
    gi, _, _ = pairG(sh, a, 1j)
    bad_lam, bad_conj = g_pres(sh, g2), g_tr(sh, gi, conj=False)
    ok(f'Omega = {O}: control (lam = 2 breaks beta; t without conj breaks t) fails', bad_lam > 1e-3 and bad_conj > 1e-3,
       f'devs {bad_lam:.2f}, {bad_conj:.2f}')
    # 2.
    a, w = rvec(N), rvec(N)
    mu = rvec(1)[0]
    wr = sh.betarow(w)
    g1 = [[(1 if r == k else 0) - mu * a[r] * wr[k] for k in range(N)] for r in range(N)]
    lhs = sh.wedge(g1)
    rhs = sh.matrix(lambda x: [p - mu * q for p, q in zip(x, sh.iota(a, sh.iw(w, x)))])
    d1 = maxdev(lhs, rhs)
    a = rvec(N)
    gi, c, b = pairG(sh, a, 1j)
    gm, _, _ = pairG(sh, a, -1j)
    Wi, Wm = sh.wedge(gi), sh.wedge(gm)
    D = sh.matrix(lambda x: sh.dpair(a, b, x))
    diff = [[p - q for p, q in zip(ri, rm)] for ri, rm in zip(Wi, Wm)]
    d2 = maxdev(diff, [[-2j * x for x in r] for r in D])
    d3 = maxdev(diff, [[2j * x for x in r] for r in D])
    ok(f'Omega = {O}: wedge(1 + mu P) = 1 + mu N, wedge(g_i) - wedge(g_-i) = -2i D_(a,b)', d1 < 1e-10 and d2 < 1e-10,
       f'devs {d1:.1e}, {d2:.1e}')
    ok(f'Omega = {O}: control (+2i) fails', d3 > 1e-3, f'dev {d3:.2f}')
    # 3.
    def ev(k):
        return [complex(1 if r == k else 0) for r in range(N)]
    e = [ev(i) for i in range(O)]
    f = [ev(O + i) for i in range(O)]

    def comb(x, s, y):
        return [p + s * q for p, q in zip(x, y)]
    vals, fam = [], []
    for i in range(O):
        fam.append(e[i])
        for j in range(O):
            for a, want in ((comb(e[i], 1, e[j]), 2 + 2 * (i == j)), (comb(e[i], 1j, e[j]), 2),
                            (comb(e[i], 1, f[j]), 2), (comb(e[i], 1j, f[j]), 2)):
                vals.append(abs(sh.beta(a, sh.t(a)) - want))
                fam.append(a)
    ops = []
    for a in fam:
        M = sh.matrix(lambda x, a=a: sh.dpair(a, sh.t(a), x))
        ops.append([z for r in M for z in r])
    rk = rank(ops)
    ok(f'Omega = {O}: beta(a, t a) of the families; their D_(a, t a) span sp', max(vals) < 1e-12 and rk == O * (2 * O + 1),
       f'rank {rk} = Omega(2 Omega + 1) = {O * (2 * O + 1)}')
    # 4.
    if O == 2:
        idx = [[S for S in range(sh.dim) if bin(S).count('1') == n] for n in range(N + 1)]

        def comm_dim(gens):
            total = 0
            for I in idx:
                k = len(I)
                rows = []
                for A in gens:
                    Ab = [[A[r][s] for s in I] for r in I]
                    # (X A - A X)[p][q] = sum_r X[p][r] A[r][q] - A[p][r] X[r][q], X[p][r] at index p*k + r
                    for p in range(k):
                        for q in range(k):
                            row = [0j] * (k * k)
                            for r in range(k):
                                row[p * k + r] += Ab[r][q]
                                row[r * k + q] -= Ab[p][r]
                            rows.append(row)
                total += k * k - rank(rows)
            return total
        gens = []
        for _ in range(5):
            a = rvec(N)
            gens.append(sh.matrix(lambda x, a=a: sh.dpair(a, sh.t(a), x)))
        want = sum(1 for n in range(N + 1) for m in range(n, -1, -2) if m <= N - n)
        d = comm_dim(gens)
        ok(f'Omega = {O}: commutant of the D_(a, t a) (number preserving)', d == want, f'{d} = {want}')
        dt = comm_dim([sh.matrix(lambda x, i=i: sh.dpair(e[i], f[i], x)) for i in range(O)])
        ok(f'Omega = {O}: control (the torus alone) has a larger commutant', dt > want, f'{dt}')

print('all checks passed' if all(results) else 'SOME CHECKS FAILED')
