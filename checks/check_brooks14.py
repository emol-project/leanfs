# Two-electron spin tensors in Sasaki's reduction (hexpr spin2e), stage E4 of the hexpr extension.
# Second quantization on N spatial orbitals (spin 1/2), the new orbital on the left; a~_{+1/2} = a_beta,
# a~_{-1/2} = -a_alpha; products coupled with the left factor first (Condon-Shortley CG); doubled spins.
#  (a) rank k: <Psi S'||Theta^k||Phi S> (Edmonds) = (-1)^(k+S'-S) sqrt([S]) prod_j L_j, L_j as in check_hexpr_lj.py,
#      for operators that change the number of electrons by an even amount (spin2e); for an odd change the sign is
#      (-1)^(k+S-S') (the two differ by (-1)^(2(S'-S)))
#  (b) the five rules: 2 recoupling by the 9j with B, C anticommuting (sign -1), 3 exchange on different orbitals
#      (-1)^(a+b-c) (-1)^(n_A n_B), 4 pair swap (-1)^(k1+k2-K), 5 adjoint of a coupled product (-1)^(a+b-c) and
#      O~(pqrs) = (-1)^(k1+k2) O(qpsr)  (Lean: cprod_nine, cprod_swap_su2, cprod_adj_su2)
#  (c) every O^{(k1k2)K}(pqrs) on up to four orbitals is a combination of orbital-ordered chains of the one-orbital
#      operators, with coefficients +-sqrt(p/q); the example of spin2e (case 1, pqrs = 2134)
#  (d) the 16 components of the one-orbital operators span all operators on one orbital (rank 16)
#  (e) the adjoint in Wigner-Eckart form: <S'||T~||S> = (-1)^(K+S-S') <S||T||S'>  (the value of lambda, Lean adj_red),
#      for an even change of the number of electrons; (-1)^(K+S'-S) for an odd change
#  Controls: rule 2 without its sign, rule 5 without (-1)^(a+b-c), (a) without sqrt([S]); they must fail.
from math import factorial as fa, sqrt
from fractions import Fraction
import itertools, random, sys

def tri(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b
def cg(j1, m1, j2, m2, J, M):
    if m1 + m2 != M or not tri(j1, j2, J) or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return 0.0
    pre = sqrt((J + 1) * fa((j1+j2-J)//2) * fa((j1-j2+J)//2) * fa((-j1+j2+J)//2) / fa((j1+j2+J)//2 + 1))
    pre *= sqrt(fa((j1+m1)//2) * fa((j1-m1)//2) * fa((j2+m2)//2) * fa((j2-m2)//2) * fa((J+M)//2) * fa((J-M)//2))
    s = 0.0
    for z in range(0, (j1 + j2 + J)//2 + 2):
        d = [z, (j1+j2-J)//2 - z, (j1-m1)//2 - z, (j2+m2)//2 - z, (J-j2+m1)//2 + z, (J-j1-m2)//2 + z]
        if min(d) < 0: continue
        s += (-1)**z / (fa(d[0]) * fa(d[1]) * fa(d[2]) * fa(d[3]) * fa(d[4]) * fa(d[5]))
    return pre * s
def D(a, b, c): return fa((a+b-c)//2) * fa((a-b+c)//2) * fa((-a+b+c)//2) / fa((a+b+c)//2 + 1)
def sixj(a, b, c, d, e, g):
    if not (tri(a, b, c) and tri(a, e, g) and tri(d, b, g) and tri(d, e, c)): return 0.0
    t = [(a+b+c)//2, (a+e+g)//2, (d+b+g)//2, (d+e+c)//2]; u = [(a+b+d+e)//2, (a+c+d+g)//2, (b+c+e+g)//2]
    s = sum((-1)**k * fa(k+1) / (fa(k-t[0]) * fa(k-t[1]) * fa(k-t[2]) * fa(k-t[3]) * fa(u[0]-k) * fa(u[1]-k)
            * fa(u[2]-k)) for k in range(max(t), min(u) + 1))
    return s * sqrt(D(a, b, c) * D(a, e, g) * D(d, b, g) * D(d, e, c))
def ninej(a, b, c, d, e, g, h, i, j):
    if not (tri(a, b, c) and tri(d, e, g) and tri(h, i, j) and tri(a, d, h) and tri(b, e, i) and tri(c, g, j)):
        return 0.0
    return sum((-1)**k * (k + 1) * sixj(a, d, h, i, j, k) * sixj(b, e, i, d, k, g) * sixj(c, g, j, k, a, b)
               for k in range(0, 2 * max(a, b, c, d, e, g, h, i, j) + 1))

def key(k, m): return (-k, -m)
def cre(p, v):
    out = {}
    for det, c in v.items():
        if p in det: continue
        sgn = (-1) ** sum(1 for x in det if x < p)
        nd = tuple(sorted(det + (p,)))
        out[nd] = out.get(nd, 0.0) + sgn * c
    return out
def ann(p, v):
    out = {}
    for det, c in v.items():
        if p not in det: continue
        sgn = (-1) ** sum(1 for x in det if x < p)
        nd = tuple(x for x in det if x != p)
        out[nd] = out.get(nd, 0.0) + sgn * c
    return out
def add(u, v, s=1.0):
    w = dict(u)
    for k_, c in v.items(): w[k_] = w.get(k_, 0.0) + s * c
    return w
def scal(v, s): return {k_: s * c for k_, c in v.items()}
def dot(u, v): return sum(c * v.get(k_, 0.0) for k_, c in u.items())
def norm(v): return sqrt(max(dot(v, v), 0.0))

# An operator: (rank, n, comp), comp(q) a function on vectors.
def couple(A, B, c, f=1.0):
    ra, na, fa_ = A; rb, nb, fb = B
    def comp(q):
        def g(v):
            out = {}
            for qa in range(-ra, ra + 1, 2):
                qb = q - qa
                if abs(qb) > rb: continue
                w = cg(ra, qa, rb, qb, c, q)
                if w: out = add(out, fa_(qa)(fb(qb)(v)), f * w)
            return out
        return g
    return (c, na + nb, comp)
def lin(terms):  # sum of c * op (same rank)
    r = terms[0][1][0]
    def comp(q):
        def g(v):
            out = {}
            for c, op in terms: out = add(out, op[2](q)(v), c)
            return out
        return g
    return (r, terms[0][1][1], comp)

I_ = (0, 0, lambda q: (lambda v: v))
def C_(k): return (1, 1, lambda q: (lambda v: cre(key(k, q), v)))
def A_(k): return (1, 1, lambda q: (lambda v: scal(ann(key(k, -q), v), (-1) ** ((1 - q) // 2))))
def one(k, name):
    C, A = C_(k), A_(k)
    CCs, AAs = couple(C, C, 0), couple(A, A, 0)
    return {'I': I_, 'C': C, 'A': A, 'CAS': couple(C, A, 0), 'CAT': couple(C, A, 2), 'CCS': couple(C, C, 0, -1.0),
            'AAS': AAs, 'CCAA': couple(couple(C, C, 0, -1.0), AAs, 0, 0.5), 'CCA': couple(CCs, A, 1, -0.5),
            'CAA': couple(C, AAs, 1, -0.5)}[name]

def rand_vec(N, seed):
    rnd = random.Random(seed)
    so = [key(k, m) for k in range(1, N + 1) for m in (1, -1)]
    v = {}
    for n in range(0, 2 * N + 1):
        for det in itertools.combinations(sorted(so), n):
            v[det] = rnd.uniform(-1, 1)
    return v
VECS = {N: [rand_vec(N, 100 * N + i) for i in range(2)] for N in (2, 3, 4)}
def opvec(op, N):  # the action of all components on the test vectors, as one long vector
    out = {}
    for q in range(-op[0], op[0] + 1, 2):
        for i, v in enumerate(VECS[N]):
            for d, c in op[2](q)(v).items(): out[(q, i, d)] = out.get((q, i, d), 0.0) + c
    return out
def same(o1, o2, N, s=1.0): return norm(add(opvec(o1, N), opvec(o2, N), -s)) < 1e-9

# ---- the two-electron tensor O^{(k1k2)K}(pqrs) = N[((a+_p a~_q)^k1 (a+_r a~_s)^k2)^K], normal order a+_p a+_r a~_s a~_q
def O(k1, k2, K, p, q, r, s):
    def comp(M):
        def g(v):
            out = {}
            for m1 in range(-k1, k1 + 1, 2):
                m2 = M - m1
                if abs(m2) > k2: continue
                w0 = cg(k1, m1, k2, m2, K, M)
                if not w0: continue
                for mu in (1, -1):
                    nu = m1 - mu
                    if abs(nu) != 1: continue
                    w1 = cg(1, mu, 1, nu, k1, m1)
                    for rho in (1, -1):
                        la = m2 - rho
                        if abs(la) != 1 or not w1: continue
                        w2 = cg(1, rho, 1, la, k2, m2)
                        if not w2: continue
                        x = A_(q)[2](nu)(v); x = A_(s)[2](la)(x); x = cre(key(r, rho), x); x = cre(key(p, mu), x)
                        out = add(out, x, w0 * w1 * w2)
            return out
        return g
    return (K, 4, comp)

def chain(names_by_orbital, ranks):  # orbitals ascending, names, ranks after each
    op = None
    for (k, nm), th in zip(names_by_orbital, ranks):
        h = one(k, nm)
        op = h if op is None else couple(h, op, th)
    return op

def solve(cols, target):  # least squares by normal equations
    n = len(cols)
    G = [[dot(cols[i], cols[j]) for j in range(n)] for i in range(n)]
    b = [dot(cols[i], target) for i in range(n)]
    # Gaussian elimination with pivoting on the (possibly singular) Gram matrix: drop dependent columns
    idx = list(range(n)); M = [G[i][:] + [b[i]] for i in range(n)]; piv = []
    r = 0
    for c in range(n):
        p = max(range(r, n), key=lambda i: abs(M[i][c]), default=None)
        if p is None or abs(M[p][c]) < 1e-10: continue
        M[r], M[p] = M[p], M[r]
        for i in range(n):
            if i != r and abs(M[i][c]) > 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[r])]
        piv.append(c); r += 1
    x = [0.0] * n
    for i, c in enumerate(piv): x[c] = M[i][n] / M[i][c]
    return x

def nice(c):  # c = +-sqrt(p/q)
    if abs(c) < 1e-12: return True
    f = Fraction(c * c).limit_denominator(200)
    return abs(float(f) - c * c) < 1e-9

def candidates(p, q, r, s, K):
    content = {}
    for o, t in ((p, 'C'), (r, 'C'), (q, 'A'), (s, 'A')):
        content.setdefault(o, []).append(t)
    names = []
    for o in sorted(content):
        nc, na = content[o].count('C'), content[o].count('A')
        opts = {(1, 0): ['C'], (0, 1): ['A'], (1, 1): ['CAS', 'CAT'], (2, 0): ['CCS'], (0, 2): ['AAS'],
                (2, 1): ['CCA'], (1, 2): ['CAA'], (2, 2): ['CCAA']}[(nc, na)]
        names.append([(o, x) for x in opts])
    out = []
    for choice in itertools.product(*names):
        rk = [one(o, nm)[0] for o, nm in choice]
        def ranks(i, prev):
            if i == len(rk):
                if prev == K: yield []
                return
            opts = [rk[0]] if i == 0 else range(abs(rk[i] - prev), rk[i] + prev + 1, 2)
            for t in opts:
                for rest in ranks(i + 1, t): yield [t] + rest
        for rs in ranks(0, 0):
            out.append((choice, rs))
    return out

# (c) decomposition into chains, all index tuples on orbitals 1..4, all types
types = [(0, 0, 0), (2, 0, 2), (0, 2, 2), (2, 2, 4), (2, 2, 0), (2, 2, 2)]
dec_cnt = dec_bad = dec_ugly = 0
for N in (4,):
    for p, q, r, s in itertools.product(range(1, N + 1), repeat=4):
        if (p, q, r, s) > (4, 4, 4, 4): continue
        if random.Random(p * 1000 + q * 100 + r * 10 + s).random() > 0.35: continue  # a sample of the 256 tuples
        for k1, k2, K in types:
            target = opvec(O(k1, k2, K, p, q, r, s), N)
            if norm(target) < 1e-9: continue
            cands = candidates(p, q, r, s, K)
            cols = [opvec(chain(ch, rs), N) for ch, rs in cands]
            x = solve(cols, target)
            res = add(target, {}, 1.0)
            for c, col in zip(x, cols): res = add(res, col, -c)
            dec_cnt += 1; dec_bad += norm(res) > 1e-8; dec_ugly += not all(nice(c) for c in x)
print(f"(c) decomposition into chains: cases {dec_cnt}, not spanned {dec_bad}, coefficient not +-sqrt(p/q) {dec_ugly}")
# the example of spin2e: case 1, pqrs = 2134, chain A C C A (orbitals 1..4)
ACCA = [(1, 'A'), (2, 'C'), (3, 'C'), (4, 'A')]
ex1 = same(O(2, 2, 4, 2, 1, 3, 4), chain(ACCA, [1, 2, 3, 4]), 4, -1.0)
ex2 = same(O(2, 0, 2, 2, 1, 3, 4), lin([(-sqrt(3) / 3, chain(ACCA, [1, 2, 1, 2])), (sqrt(6) / 3, chain(ACCA, [1, 2, 3, 2]))]), 4)
print(f"(c) spin2e example O^(11)2(2134) = -[1/2,1,3/2,2]: {ex1}; O^(10)1(2134) = -sqrt3/3[..] + sqrt6/3[..]: {ex2}")

# (b) rules
r2 = r2c = r3 = r4 = 0
for k1, k2, K in [(0, 0, 0), (2, 0, 2), (2, 2, 4), (2, 2, 0), (0, 2, 2), (2, 2, 2)]:
    A, B, C, Dd = C_(2), A_(1), C_(3), A_(4)
    lhs = couple(couple(A, B, k1), couple(C, Dd, k2), K)
    terms = []
    for x in (0, 2):
        for y in (0, 2):
            w = -sqrt((k1 + 1) * (k2 + 1) * (x + 1) * (y + 1)) * ninej(1, 1, k1, 1, 1, k2, x, y, K)
            if abs(w) > 1e-12 and tri(x, y, K): terms.append((w, couple(couple(A, C, x), couple(B, Dd, y), K)))
    r2 += not same(lhs, lin(terms), 4)
    r2c += same(lhs, lin([(-w, o) for w, o in terms]), 4)  # control: without the sign it must fail
    r4 += not same(O(k1, k2, K, 2, 1, 3, 4), O(k2, k1, K, 3, 4, 2, 1), 4, (-1) ** ((k1 + k2 - K) // 2))
names1 = ['C', 'A', 'CAS', 'CAT', 'CCS', 'AAS', 'CCA', 'CAA', 'CCAA']
for na, nb in itertools.product(names1, repeat=2):
    A, B = one(2, na), one(1, nb)
    for c in range(abs(A[0] - B[0]), A[0] + B[0] + 1, 2):
        sgn = (-1) ** ((A[0] + B[0] - c) // 2) * (-1) ** (A[1] * B[1])
        r3 += not same(couple(A, B, c), couple(B, A, c), 2, sgn)
print(f"(b) rule 2 (9j, sign -1) bad {r2} (control without sign holds {r2c}); rule 3 bad {r3}; rule 4 bad {r4}")

# rule 5 and (e): adjoints with matrices on the Fock space of N orbitals
def basis(N):
    so = sorted(key(k, m) for k in range(1, N + 1) for m in (1, -1))
    return [det for n in range(2 * N + 1) for det in itertools.combinations(so, n)]
def matrix(op, q, N):
    B = basis(N); ix = {d: i for i, d in enumerate(B)}
    M = {}
    for j, d in enumerate(B):
        for e, c in op[2](q)({d: 1.0}).items():
            if abs(c) > 1e-14: M[(ix[e], j)] = M.get((ix[e], j), 0.0) + c
    return M
def tilde(op, N):  # T~_q = (-1)^(K-q) (T_{-q})^T, as an operator
    K = op[0]; B = basis(N); ix = {d: i for i, d in enumerate(B)}
    mats = {q: matrix(op, -q, N) for q in range(-K, K + 1, 2)}
    def comp(q):
        Mt = mats[q]; ph = (-1) ** ((K - q) // 2)
        def g(v):
            out = {}
            for (i, j), c in Mt.items():
                x = v.get(B[i])
                if x: out[B[j]] = out.get(B[j], 0.0) + ph * c * x
            return out
        return g
    return (K, op[1], comp)
r5 = r5c = r5O = 0
for na, nb in [('C', 'A'), ('A', 'C'), ('CAT', 'C'), ('C', 'CAS'), ('CCS', 'A'), ('A', 'CAA'), ('CAT', 'CAT')]:
    A, B = one(2, na), one(1, nb)
    for c in range(abs(A[0] - B[0]), A[0] + B[0] + 1, 2):
        lhs = tilde(couple(A, B, c), 2)
        rhs = couple(tilde(B, 2), tilde(A, 2), c)
        sg = (-1) ** ((A[0] + B[0] - c) // 2)
        r5 += not same(lhs, rhs, 2, sg)
        r5c += (sg == -1) and same(lhs, rhs, 2, 1.0)
for k1, k2, K in types:
    for p, q, r, s in [(2, 1, 3, 4), (1, 1, 2, 2), (3, 1, 3, 2), (2, 2, 1, 1)]:
        r5O += not same(tilde(O(k1, k2, K, p, q, r, s), 4), O(k1, k2, K, q, p, s, r), 4, (-1) ** ((k1 + k2) // 2))
print(f"(b) rule 5: coupled product bad {r5} (control holds {r5c}); O~(pqrs) = (-1)^(k1+k2) O(qpsr) bad {r5O}")

# (d) the 16 components on one orbital
B1 = basis(1)
rows = []
for nm in ['I', 'C', 'A', 'CAS', 'CAT', 'CCS', 'AAS', 'CCA', 'CAA', 'CCAA']:
    op = one(1, nm)
    for q in range(-op[0], op[0] + 1, 2):
        M = matrix(op, q, 1)
        rows.append([M.get((i, j), 0.0) for i in range(4) for j in range(4)])
def rank(rows):
    R = [r[:] for r in rows]; rk = 0; ncol = len(R[0])
    for c in range(ncol):
        p = max(range(rk, len(R)), key=lambda i: abs(R[i][c]), default=None)
        if p is None or abs(R[p][c]) < 1e-10: continue
        R[rk], R[p] = R[p], R[rk]
        for i in range(len(R)):
            if i != rk:
                f = R[i][c] / R[rk][c]
                R[i] = [a - f * b for a, b in zip(R[i], R[rk])]
        rk += 1
    return rk
rk16 = rank(rows)
print(f"(d) one-orbital operators: {len(rows)} components, rank {rk16}")

# (a) and (e) with CSFs (new orbital on the left)
def orb_state(k, f):
    if f == 'vac': return (0, lambda m: (lambda v: v))
    if f == 'one': return (1, lambda m: (lambda v: cre(key(k, m), v)))
    return (0, lambda m: (lambda v: cre(key(k, 1), cre(key(k, -1), v))))
def csf(fs, Ss):
    st = {0: {(): 1.0}}; S0 = 0
    for k, (f, S) in enumerate(zip(fs, Ss), start=1):
        sf, F = orb_state(k, f); new = {}
        for M in range(-S, S + 1, 2):
            v = {}
            for m in range(-sf, sf + 1, 2):
                if (M - m) in st:
                    w = cg(sf, m, S0, M - m, S, M)
                    if w: v = add(v, F(m)(st[M - m]), w)
            new[M] = v
        st, S0 = new, S
    return st
def edmonds(bra, ket, op, Sb, Sk):  # <Sb||T||Sk> from a nonzero CG
    K = op[0]
    for M in range(-Sb, Sb + 1, 2):
        for q in range(-K, K + 1, 2):
            Mp = M - q
            if abs(Mp) > Sk: continue
            w = cg(Sk, Mp, K, q, Sb, M)
            if abs(w) > 1e-6: return dot(bra[M], op[2](q)(ket[Mp])) * sqrt(Sb + 1) / w
    return 0.0
SP = {'vac': (0, 0), 'one': (1, 1), 'dbl': (0, 2)}; BYN = {0: 'vac', 1: 'one', 2: 'dbl'}
DELTA = {'I': 0, 'C': 1, 'A': -1, 'CAS': 0, 'CAT': 0, 'CCS': 2, 'AAS': -2, 'CCAA': 0, 'CCA': 1, 'CAA': -1}
RONE = {}
def r1(g, h, f):
    if (g, h, f) not in RONE:
        sg, sf, op = SP[g][0], SP[f][0], one(1, h)
        if not tri(op[0], sf, sg): RONE[(g, h, f)] = 0.0
        else:
            bra, ket = csf([g], [sg]), csf([f], [sf]); s = 0.0; M = sg
            for q in range(-op[0], op[0] + 1, 2):
                if abs(M - q) <= sf: s += cg(op[0], q, sf, M - q, sg, M) * dot(bra[M], op[2](q)(ket[M - q]))
            RONE[(g, h, f)] = s
    return RONE[(g, h, f)]
rnd = random.Random(5)
ca = bada = ca_ctrl = ce = bade = codd = 0
for trial in range(1500):
    N = rnd.choice([2, 3])
    hs = [rnd.choice(list(DELTA)) for _ in range(N)]
    fs = [rnd.choice(list(SP)) for _ in range(N)]
    ng = [SP[f][1] + DELTA[h] for f, h in zip(fs, hs)]
    if min(ng) < 0 or max(ng) > 2: continue
    gs = [BYN[x] for x in ng]
    def ch(sp):
        out, prev = [], 0
        for x in sp:
            c = rnd.choice(list(range(abs(x - prev), x + prev + 1, 2))); out.append(c); prev = c
        return out
    ops = [one(k + 1, hs[k]) for k in range(N)]
    Phi, Psi, th = ch([SP[f][0] for f in fs]), ch([SP[g][0] for g in gs]), ch([o[0] for o in ops])
    if not tri(th[-1], Phi[-1], Psi[-1]): continue
    Th = ops[0]
    for k in range(1, N): Th = couple(ops[k], Th, th[k])
    bra, ket = csf(gs, Psi), csf(fs, Phi)
    red = edmonds(bra, ket, Th, Psi[-1], Phi[-1])
    p, nTh, P0, S0, T0 = 1.0, 0, 0, 0, 0
    for k in range(N):
        s = (-1) ** (nTh * SP[fs[k]][1])
        nj = ninej(ops[k][0], T0, th[k], SP[fs[k]][0], P0, Phi[k], SP[gs[k]][0], S0, Psi[k])
        p *= s * sqrt((th[k] + 1) * (P0 + 1) * (Psi[k] + 1)) * nj * sqrt(SP[gs[k]][0] + 1) * r1(gs[k], hs[k], fs[k])
        nTh += ops[k][1]; P0, S0, T0 = Phi[k], Psi[k], th[k]
    K, Sp, S = th[-1], Psi[-1], Phi[-1]
    even = sum(DELTA[h] for h in hs) % 2 == 0  # number of electrons changed by an even amount
    pred = (-1) ** (((K + Sp - S) if even else (K + S - Sp)) // 2) * sqrt(S + 1) * p
    ca += 1; bada += abs(red - pred) > 1e-9; codd += not even; ca_ctrl += abs(red) > 1e-9 and abs(red - pred / sqrt(S + 1)) < 1e-9 and S > 0
    # (e) the adjoint in Wigner-Eckart form, from <S M|T_{-q}|S' M'> (real)
    def tl(q):
        def g(v):  # only used through matrix elements below
            return v
        return g
    redt = None
    for M in range(-S, S + 1, 2):
        for q in range(-K, K + 1, 2):
            Mp = M - q
            if abs(Mp) > Sp: continue
            w = cg(Sp, Mp, K, q, S, M)
            if abs(w) > 1e-6:
                el = (-1) ** ((K - q) // 2) * dot(bra[Mp], Th[2](-q)(ket[M]))  # <S M|T~_q|S' M'> = (-1)^(K-q) <S' M'|T_-q|S M>
                redt = el * sqrt(S + 1) / w; break
        if redt is not None: break
    if redt is not None and abs(red) > 1e-9:
        ce += 1; bade += abs(redt - (-1) ** (((K + S - Sp) if even else (K + Sp - S)) // 2) * red) > 1e-9
print(f"(a) <S'||Theta^k||S> = (-1)^(k+S'-S) sqrt([S]) prod L_j (number conserving; (-1)^(k+S-S') for an odd change, "
      f"{codd} cases): cases {ca}, bad {bada}; control without sqrt([S]) holds {ca_ctrl}")
print(f"(e) <S||T~||S'> = (-1)^(K+S-S') <S'||T||S>: cases {ce}, bad {bade}")

ok = (dec_bad == 0 and dec_ugly == 0 and dec_cnt > 50 and ex1 and ex2 and r2 == 0 and r2c == 0 and r3 == 0 and r4 == 0
      and r5 == 0 and r5c == 0 and r5O == 0 and rk16 == 16 and len(rows) == 16 and bada == 0 and ca > 100
      and ca_ctrl == 0 and bade == 0 and ce > 50)
print("all checks passed" if ok else "FAILED")
sys.exit(0 if ok else 1)
