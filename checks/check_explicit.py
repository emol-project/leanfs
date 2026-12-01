# C check: coulomb_two_shell_explicit against a brute-force second-quantized computation (standard library only).
# Two shells j1 = e1/2, j2 = e2/2; n + 2 electrons (n = 0, 1). Physical states are built from Slater determinants:
# shell states j^k J by coupling one more electron (a†_m on the left, CG <j m J0 M0|J M>) and Gram-Schmidt, the two-shell
# CSF (j1^n1 x, j2^n2 y) J by CG <x mx y my|J M> with the shell-1 creators on the left. The normalized cfp are read off
# the states: f(t; r) = <t| sum CG a† r> / sqrt(k+1). V = sum_a R_a sum_q (-1)^q T_q(1) U_-q(2), with
# <b m|T_q|b' m'> = <b' m' k q|b m> rho(b, b') / sqrt(2 j_b + 1), as the two-body operator sum v(ab,cd) a†a a†b ad ac.
# The formula of coulomb_two_shell_explicit (cLeft, cRight, pairE, Edmonds' pair element) is compared with
# <t|V|s> lam_s / lam_t, lam = sqrt((e1+1)^n1 (e2+1)^n2 / (J+1)), the scale of Lean's orthonormal CSFs (bilinear form
# bl = physical / (e+1) on each shell); lam_s / lam_t = 1 when t, s have the same occupations.
# Usage: python3 check_explicit.py
import random
from math import factorial as fa, sqrt
from itertools import product

def tri(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b

def cg(j1, m1, j2, m2, J, M):
    if m1 + m2 != M or not tri(j1, j2, J) or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return 0.0
    a = (j1 + j2 - J)//2
    pre = sqrt((J + 1) * fa(a) * fa((j1 - j2 + J)//2) * fa((-j1 + j2 + J)//2) / fa((j1 + j2 + J)//2 + 1))
    pre *= sqrt(fa((j1+m1)//2)*fa((j1-m1)//2)*fa((j2+m2)//2)*fa((j2-m2)//2)*fa((J+M)//2)*fa((J-M)//2))
    s = 0.0
    for z in range(0, a + 1):
        d = [z, a - z, (j1 - m1)//2 - z, (j2 + m2)//2 - z, (J - j2 + m1)//2 + z, (J - j1 - m2)//2 + z]
        if min(d) < 0: continue
        p = 1
        for x in d: p *= fa(x)
        s += (-1)**z / p
    return pre * s

def delta(a, b, c): return fa((a+b-c)//2) * fa((a-b+c)//2) * fa((-a+b+c)//2) / fa((a+b+c)//2 + 1)

def sixj(a, b, c, d, e, g):
    if not (tri(a, b, c) and tri(a, e, g) and tri(d, b, g) and tri(d, e, c)): return 0.0
    s = 0.0
    lo = max(a+b+c, a+e+g, d+b+g, d+e+c)//2; hi = min(a+b+d+e, b+c+e+g, c+a+g+d)//2
    for t in range(lo, hi + 1):
        s += (-1)**t * fa(t + 1) / (fa(t - (a+b+c)//2) * fa(t - (a+e+g)//2) * fa(t - (d+b+g)//2) * fa(t - (d+e+c)//2)
                                     * fa((a+b+d+e)//2 - t) * fa((b+c+e+g)//2 - t) * fa((c+a+g+d)//2 - t))
    return s * sqrt(delta(a, b, c) * delta(a, e, g) * delta(d, b, g) * delta(d, e, c))

def ms(j): return range(-j, j + 1, 2)

# ---- second quantization: a state is a dict {sorted tuple of orbitals: amplitude} ----
def cre(o, st):
    out = {}
    for d, x in st.items():
        if o in d: continue
        pos = sum(1 for y in d if y < o)
        nd = tuple(sorted(d + (o,)))
        out[nd] = out.get(nd, 0) + (-1)**pos * x
    return out
def ann(o, st):
    out = {}
    for d, x in st.items():
        if o not in d: continue
        pos = d.index(o)
        nd = d[:pos] + d[pos+1:]
        out[nd] = out.get(nd, 0) + (-1)**pos * x
    return out
def add(a, b, c=1.0):
    r = dict(a)
    for d, x in b.items(): r[d] = r.get(d, 0) + c * x
    return r
def dot(a, b): return sum(x * b.get(d, 0) for d, x in a.items())
def scale(a, c): return {d: c * x for d, x in a.items()}
VAC = {(): 1.0}

def run(e1, e2, n, trial, scaled=True):
    rnd = random.Random(1000 * e1 + 100 * e2 + 10 * n + trial)
    sh = {0: e1, 1: e2}
    def orb(b, m): return b * 100 + (sh[b] + m)//2
    # shell states: S[b][k] = list of (J, label, {M: state}); cfp F[b][k][(t, r)] (t of k+1, r of k)
    S = {b: {0: [(0, 0, {0: VAC})]} for b in (0, 1)}
    F = {b: {} for b in (0, 1)}
    for b in (0, 1):
        j = sh[b]
        for k in range(0, 3):
            cand = {}
            for (J0, a0, st0) in S[b][k]:
                for J in range(abs(j - J0), j + J0 + 1, 2):
                    vec = {M: {} for M in ms(J)}
                    for M in ms(J):
                        for m in ms(j):
                            M0 = M - m
                            if abs(M0) > J0: continue
                            c = cg(j, m, J0, M0, J, M)
                            if c: vec[M] = add(vec[M], cre(orb(b, m), st0[M0]), c)
                    cand.setdefault(J, []).append(vec)
            new = []
            for J, vecs in sorted(cand.items()):
                basis = []
                for v in vecs:
                    w = {M: dict(v[M]) for M in v}
                    for u in basis:
                        c = dot(u[J], w[J])
                        for M in w: w[M] = add(w[M], u[M], -c)
                    nn = sqrt(max(dot(w[J], w[J]), 0))
                    if nn > 1e-9: basis.append({M: scale(w[M], 1/nn) for M in w})
                for a, u in enumerate(basis): new.append((J, a, u))
            S[b][k + 1] = new
            for ti, (J, a, u) in enumerate(new):
                for ri, (J0, a0, st0) in enumerate(S[b][k]):
                    if not tri(j, J0, J): continue
                    v = {}
                    for m in ms(j):
                        M0 = J - m
                        if abs(M0) > J0: continue
                        v = add(v, cre(orb(b, m), st0[M0]), cg(j, m, J0, M0, J, J))
                    F[b][(k, ti, ri)] = dot(u[J], v) / sqrt(k + 1)
    # CSFs of N electrons: (n1, ti, n2, si, J); x = S[0][n1][ti][0], y = S[1][n2][si][0]
    def csfs(N):
        out = []
        for n1 in range(0, N + 1):
            n2 = N - n1
            if n1 not in S[0] or n2 not in S[1]: continue
            for ti, (x, _, _) in enumerate(S[0][n1]):
                for si, (y, _, _) in enumerate(S[1][n2]):
                    for J in range(abs(x - y), x + y + 1, 2):
                        out.append((n1, ti, n2, si, J))
        return out
    def X(c): return S[0][c[0]][c[1]][0]
    def Y(c): return S[1][c[2]][c[3]][0]
    def state(c):
        J = c[4]; x, y = X(c), Y(c); st = {}
        for mx in ms(x):
            my = J - mx
            if abs(my) > y: continue
            a = S[0][c[0]][c[1]][2][mx]; b2 = S[1][c[2]][c[3]][2][my]
            co = cg(x, mx, y, my, J, J)
            if co == 0: continue
            for d1, u in a.items():
                for d2, v in b2.items():
                    d = tuple(sorted(d1 + d2)); st[d] = st.get(d, 0) + co * u * v
        return st
    # operators
    ks = list(range(0, 2 * max(e1, e2) + 1, 2))
    R = {k: rnd.uniform(-1, 1) for k in ks}
    r1 = {(k, b, c): rnd.uniform(-1, 1) for k in ks for b in (0, 1) for c in (0, 1)}
    r2 = {(k, b, c): rnd.uniform(-1, 1) for k in ks for b in (0, 1) for c in (0, 1)}
    orbs = [(b, m) for b in (0, 1) for m in ms(sh[b])]
    def T(rho, k, q, b, m, c, mc): return cg(sh[c], mc, k, q, sh[b], m) * rho[(k, b, c)] / sqrt(sh[b] + 1)
    v = {}
    for (ba, ma), (bb, mb), (bc, mc), (bd, md) in product(orbs, repeat=4):
        if ma + mb != mc + md: continue
        s = 0.0
        for k in ks:
            q = ma - mc
            if abs(q) > k: continue
            s += R[k] * (-1)**((q//2)) * T(r1, k, q, ba, ma, bc, mc) * T(r2, k, -q, bb, mb, bd, md)
        if s: v[(orb(ba, ma), orb(bb, mb), orb(bc, mc), orb(bd, md))] = s
    def Vapp(st):
        out = {}
        for (a, b, c, d), x in v.items():
            w = cre(a, cre(b, ann(d, ann(c, st))))
            if w: out = add(out, w, x)
        return out
    # explicit formula
    def f(b, k, t, r): return F[b].get((k, t, r), 0.0)
    def cLeft(t, m, z0, z):   # t: N+1, m: N
        if (t[2], t[3]) != (m[2], m[3]) or t[0] != m[0] + 1: return 0.0
        x, xt, y = X(m), X(t), Y(m)
        if not tri(e1, x, xt): return 0.0
        return sqrt(m[0] + 1) * (-1)**((e1 + x + y + z)//2) * sqrt((xt + 1) * (z0 + 1)) * \
            sixj(e1, x, xt, y, z, z0) * f(0, m[0], t[1], m[1])
    def cRight(t, m, z0, z):
        if (t[0], t[1]) != (m[0], m[1]) or t[2] != m[2] + 1: return 0.0
        x, y, yt = X(m), Y(m), Y(t)
        if not tri(e2, y, yt): return 0.0
        return sqrt(m[2] + 1) * (-1)**m[0] * (-1)**((e2 + x + yt + z0)//2) * sqrt((yt + 1) * (z0 + 1)) * \
            sixj(e2, y, yt, x, z, z0) * f(1, m[2], t[3], m[3])
    def cOne(b, t, m, z0, z): return cRight(t, m, z0, z) if b else cLeft(t, m, z0, z)
    C1 = csfs(n + 1); C0 = csfs(n)
    def pairE(xb, yb, pi, t, m):
        x, y, z, z0 = sh[xb], sh[yb], t[4], m[4]
        s = 0.0
        for j in C1:
            z1 = j[4]
            if not (tri(y, z0, z1) and tri(x, z1, z)): continue
            s += cOne(xb, t, j, z1, z) * cOne(yb, j, m, z0, z1) * sqrt((z + 1) * (z1 + 1)) / \
                sqrt((x + 1) * (y + 1) * (z0 + 1)) * sixj(x, y, pi, z0, z, z1)
        return s
    pairs = [(b1, b2, pi) for b1 in (0, 1) for b2 in (0, 1)
             for pi in range(abs(sh[b1] - sh[b2]), sh[b1] + sh[b2] + 1, 2)]
    def G(i, jj):
        b1, b2, pi = i; b3, b4, _ = jj
        x1, x2, x3, x4 = sh[b1], sh[b2], sh[b3], sh[b4]
        return sum(R[k] * r1[(k, b1, b3)] * r2[(k, b2, b4)] * (-1)**((x3 + x2 + pi)//2) * sixj(x1, x2, pi, x4, x3, k)
                   for k in ks if tri(k, x3, x1) and tri(k, x4, x2))
    def formula(t, s):
        z = t[4]; tot = 0.0
        PE = {}
        for i in pairs:
            for m in C0:
                PE[(i, 't', m)] = pairE(i[0], i[1], i[2], t, m)
                PE[(i, 's', m)] = pairE(i[0], i[1], i[2], s, m)
        for i in pairs:
            for jj in pairs:
                if jj[2] != i[2]: continue
                g = G(i, jj)
                if g == 0: continue
                pi = i[2]; x1, x2, x3, x4 = sh[i[0]], sh[i[1]], sh[jj[0]], sh[jj[1]]
                acc = 0.0
                for m in C0:
                    z0 = m[4]
                    if not tri(pi, z0, z): continue
                    acc += (-1)**((x1 + x2 + z0 + z)//2 + (x3 + x4 + z0 + z)//2) * (pi + 1) * (z0 + 1) * \
                        (x3 + 1) * (x4 + 1) / (z + 1) * PE[(i, 't', m)] * PE[(jj, 's', m)]
                tot += g * acc
        return tot
    C2 = csfs(n + 2)
    res = []
    for t in C2:
        for s in C2:
            if s[4] != t[4]: continue
            phys = dot(state(t), Vapp(state(s)))
            lam = lambda c: sqrt((e1 + 1)**c[0] * (e2 + 1)**c[2] / (c[4] + 1))
            lean = formula(t, s)
            same = (t[0] == s[0])
            res.append((same, phys * (lam(s) / lam(t) if scaled else 1.0), lean))
    return res

tot = bad = badsame = cnt_same = cnt_diff = baddiff_unscaled = 0
for e1 in (1, 3, 5):
    for e2 in (1, 3, 5):
        for n in (0, 1):
            for trial in range(2):
                for (same, p, l) in run(e1, e2, n, trial):
                    tot += 1
                    if same: cnt_same += 1
                    else: cnt_diff += 1
                    if abs(p - l) > 1e-9 * max(1, abs(p)):
                        bad += 1
                        if same: badsame += 1
print(f"{tot} elements ({cnt_same} with equal occupations, {cnt_diff} changing them), "
      f"coulomb_two_shell_explicit bad: {bad}")
for e1, e2 in ((1, 3), (3, 5)):
    rs = run(e1, e2, 0, 0, scaled=False)
    d = [(p, l) for (same, p, l) in rs if not same and abs(p) > 1e-9]
    nb = sum(1 for (p, l) in d if abs(p - l) > 1e-9 * max(1, abs(p)))
    print(f"control e1={e1} e2={e2}: without the scale lam, occupation-changing elements bad: {nb} of {len(d)}")
assert bad == 0
