# Sasaki's recursion as in hexpr, against OrbStep.orb_step iterated (stage D4).
# Spatial orbitals k = 1..N (spin 1/2 each), CSFs built with the new orbital on the left,
#   Phi_k = (f_k Phi_{k-1})^{Phi_k}  (f_k: vacuum, a+_m, a+_up a+_down),
# operators built the same way from one-orbital tensor operators,
#   Theta_k = (h_k Theta_{k-1})^{theta_k}  (h_k: 1, a+, a~, (a+a+)^0, (a~a~)^0, (a+a~)^0, (a+a~)^1, three and four),
# all with Condon-Shortley CG (unitary couplings) and second quantization (the fermion signs come by themselves).
#  1. The reduced element R = sum (theta q Phi M'|Psi M) <Psi_M|Theta_q|Phi_M'> (for all M) equals the product of the
#     steps of orb_step in unitary normalization:
#       R_N = prod_k (-1)^(n(Theta_{k-1}) n(f_k)) sqrt([theta_k][Phi_k][g_k][Psi_{k-1}]) {9j} r(g_k, h_k, f_k),
#     {9j} = {h_k theta_{k-1} theta_k; f_k Phi_{k-1} Phi_k; g_k Psi_{k-1} Psi_k}, r the one-orbital reduced element.
#  2. For rank 0 (theta_N = 0, Psi_N = Phi_N = S): <Psi|Theta|Phi> = prod_j L_j, hexpr's
#       L_j = (-1)^(n(Theta_{j-1}) n(f_j)) sqrt([theta_j][Phi_{j-1}][Psi_j]) {9j} <g~ h f>,  <g~ h f> = sqrt([g]) r.
#  Controls: without the fermion sign; with [Phi_{k-1}] in place of [Phi_k] in 1; with f and g exchanged in the 9j.
from math import factorial as fa, sqrt
import random, sys

def tri(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b

def cg(j1, m1, j2, m2, J, M):  # doubled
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

# ---- Fock space: spin orbital (k, m), m = +1/-1 (doubled); a determinant is the sorted tuple of keys, creators from
# left to right; the key puts higher orbitals first, so the new orbital is on the left.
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
def dot(u, v): return sum(c * v.get(k_, 0.0) for k_, c in u.items())

# An operator of rank r: (r, n, comp) with comp(q) a function on vectors.
def couple(A, B, c):  # (A B)^c, A after B
    ra, na, fa_ = A; rb, nb, fb = B
    def comp(q):
        def f(v):
            out = {}
            for qa in range(-ra, ra + 1, 2):
                qb = q - qa
                if abs(qb) > rb: continue
                w = cg(ra, qa, rb, qb, c, q)
                if w: out = add(out, fa_(qa)(fb(qb)(v)), w)
            return out
        return f
    return (c, na + nb, comp)

def one_ops(k):
    I = (0, 0, lambda q: (lambda v: v))
    cr = (1, 1, lambda q: (lambda v: cre(key(k, q), v)))
    an = (1, 1, lambda q: (lambda v: {d: (-1) ** ((1 - q) // 2) * c for d, c in ann(key(k, -q), v).items()}))
    P = couple(cr, cr, 0); Q = couple(an, an, 0)
    return {'1': I, 'a+': cr, 'a~': an, '(a+a+)0': P, '(a~a~)0': Q, '(a+a~)0': couple(cr, an, 0),
            '(a+a~)1': couple(cr, an, 2), '(a+(a~a~)0)': couple(cr, Q, 1), '((a+a+)0a~)': couple(P, an, 1),
            '((a+a+)0(a~a~)0)': couple(P, Q, 0)}

def orb_state(k, f):  # (spin, n, comp(m) as creator operator)
    if f == 'vac': return (0, 0, lambda m: (lambda v: v))
    if f == 'one': return (1, 1, lambda m: (lambda v: cre(key(k, m), v)))
    return (0, 2, lambda m: (lambda v: cre(key(k, 1), cre(key(k, -1), v))))

def csf(fs, Ss):  # fs[k-1], Ss[k-1] = Phi_k; returns M -> vector
    st = {0: {(): 1.0}}; S0 = 0
    for k, (f, S) in enumerate(zip(fs, Ss), start=1):
        sf, _, F = orb_state(k, f)
        new = {}
        for M in range(-S, S + 1, 2):
            v = {}
            for m in range(-sf, sf + 1, 2):
                M0 = M - m
                if M0 not in st: continue
                w = cg(sf, m, S0, M0, S, M)
                if w: v = add(v, F(m)(st[M0]), w)
            new[M] = v
        st, S0 = new, S
    return st

def red(bra, ket, op, Sb, Sk):  # sum (theta q Sk M'|Sb M) <bra_M|op_q|ket_M'> for all M
    r, _, comp = op
    vals = []
    for M in range(-Sb, Sb + 1, 2):
        s = 0.0
        for q in range(-r, r + 1, 2):
            Mp = M - q
            if abs(Mp) > Sk: continue
            w = cg(r, q, Sk, Mp, Sb, M)
            if w: s += w * dot(bra[M], comp(q)(ket[Mp]))
        vals.append(s)
    return vals

SP = {'vac': (0, 0), 'one': (1, 1), 'dbl': (0, 2)}
OPS1 = one_ops(1)
RONE = {}
for g in SP:
    for h, op in OPS1.items():
        for f in SP:
            sg, sf = SP[g][0], SP[f][0]
            if not tri(op[0], sf, sg): RONE[(g, h, f)] = 0.0; continue
            RONE[(g, h, f)] = red(csf([g], [sg]), csf([f], [sf]), op, sg, sf)[0]

DELTA = {'1': 0, 'a+': 1, 'a~': -1, '(a+a+)0': 2, '(a~a~)0': -2, '(a+a~)0': 0, '(a+a~)1': 0,
         '(a+(a~a~)0)': -1, '((a+a+)0a~)': 1, '((a+a+)0(a~a~)0)': 0}
BYN = {0: 'vac', 1: 'one', 2: 'dbl'}
random.seed(7)
cnt = bad = bad_M = nonzero = c_sign = c_prev = c_swap = 0
cnt0 = bad0 = 0
worst = 0.0
names = list(OPS1)
for trial in range(6000):
    N = random.choice([2, 3, 3, 4])
    hs = [random.choice(names) for _ in range(N)]
    fs = [random.choice(list(SP)) for _ in range(N)]
    ng = [SP[f][1] + DELTA[h] for f, h in zip(fs, hs)]
    if min(ng) < 0 or max(ng) > 2: continue
    gs = [BYN[x] for x in ng]
    ops = [one_ops(k)[hs[k - 1]] for k in range(1, N + 1)]
    def chain(spins):  # random allowed intermediate couplings
        out, prev = [], 0
        for s in spins:
            c = random.choice([x for x in range(abs(s - prev), s + prev + 1, 2)])
            out.append(c); prev = c
        return out
    Phi = chain([SP[f][0] for f in fs]); Psi = chain([SP[g][0] for g in gs]); th = chain([o[0] for o in ops])
    if not tri(th[-1], Phi[-1], Psi[-1]): continue
    Theta = ops[0]
    for k in range(1, N): Theta = couple(ops[k], Theta, th[k])
    vals = red(csf(gs, Psi), csf(fs, Phi), Theta, Psi[-1], Phi[-1])
    direct = vals[0]
    bad_M += max(abs(x - direct) for x in vals) > 1e-9
    def product(sign=True, prev=False, swap=False):
        p, nTh, P0, S0, T0 = 1.0, 0, 0, 0, 0
        for k in range(N):
            nf = SP[fs[k]][1]
            s = (-1) ** (nTh * nf) if sign else 1
            dimP = (P0 + 1) if prev else (Phi[k] + 1)
            f9, g9 = (SP[gs[k]][0], SP[fs[k]][0]) if swap else (SP[fs[k]][0], SP[gs[k]][0])
            nj = ninej(ops[k][0], T0, th[k], f9, P0, Phi[k], g9, S0, Psi[k])
            p *= s * sqrt((th[k] + 1) * dimP * (SP[gs[k]][0] + 1) * (S0 + 1)) * nj * RONE[(gs[k], hs[k], fs[k])]
            nTh += ops[k][1]; P0, S0, T0 = Phi[k], Psi[k], th[k]
        return p
    pred = product()
    d = abs(direct - pred); worst = max(worst, d)
    cnt += 1; bad += d > 1e-9; nonzero += abs(direct) > 1e-9
    c_sign += abs(product(sign=False) - direct) > 1e-9
    c_prev += abs(product(prev=True) - direct) > 1e-9
    c_swap += abs(product(swap=True) - direct) > 1e-9
    if th[-1] == 0 and Psi[-1] == Phi[-1]:  # hexpr's product form for rank 0
        S = Phi[-1]
        ordinary = dot(csf(gs, Psi)[S], Theta[2](0)(csf(fs, Phi)[S]))
        p, nTh, P0, S0, T0 = 1.0, 0, 0, 0, 0
        for k in range(N):
            s = (-1) ** (nTh * SP[fs[k]][1])
            nj = ninej(ops[k][0], T0, th[k], SP[fs[k]][0], P0, Phi[k], SP[gs[k]][0], S0, Psi[k])
            ghf = sqrt(SP[gs[k]][0] + 1) * RONE[(gs[k], hs[k], fs[k])]
            p *= s * sqrt((th[k] + 1) * (P0 + 1) * (Psi[k] + 1)) * nj * ghf
            nTh += ops[k][1]; P0, S0, T0 = Phi[k], Psi[k], th[k]
        cnt0 += 1; bad0 += abs(ordinary - p) > 1e-9

print(f"orb_step iterated (unitary): cases {cnt} (nonzero {nonzero}), bad {bad}, max diff {worst:.1e}; "
      f"M-dependence bad {bad_M}")
print(f"hexpr prod L_j for rank 0: cases {cnt0}, bad {bad0}")
print(f"controls (must be > 0): no fermion sign {c_sign}, [Phi_(k-1)] for [Phi_k] {c_prev}, f and g exchanged {c_swap}")
ok = bad == 0 and bad_M == 0 and bad0 == 0 and nonzero > 100 and cnt0 > 20 and c_sign > 0 and c_prev > 0 and c_swap > 0
print("all checks passed" if ok else "FAILED")
sys.exit(0 if ok else 1)
