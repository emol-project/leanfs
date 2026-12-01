# E check: coulomb_jj_edmonds against a brute-force textbook computation (standard library only).
# Two shells j1, j2 with one electron each, coupled to J. Tensor operators T_a, U_a of rank k (k even, doubled units)
# between the shells are given by their Edmonds reduced elements rho(b, b') (random), through
#   <b m|T_q|b' m'> = <b' m' k q|b m> rho(b, b') / sqrt(2 j_b + 1)      (IsEdmonds),
# and V = sum_a R_a sum_q (-1)^q T_q(1) U_-q(2) (dotStd, R_a random). The two-electron state
# Psi = (|(12)JM> - P|(12)JM>)/sqrt(2) is built from Clebsch-Gordan coefficients (Racah's formula), and
# <Psi| V + P V P |Psi> (the two-body operator on two electrons, as twoBody) is compared with
#   gE(12,12) + gE(21,21) - sigma (gE(12,21) + gE(21,12)),   sigma = (-1)^(e1+e2+(e1+e2+J)/2),
#   gE(b1 b2 b3 b4) = sum_a R_a rho1(b1 b3) rho2(b2 b4) (-1)^((x3+x2+J)/2) {x1 x2 J; x4 x3 k}   (Edmonds (7.1.6)).
# Usage: python3 check_edmonds.py
import random
from math import factorial as f, sqrt

def tri(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b

def cg(j1, m1, j2, m2, J, M):                    # <j1 m1 j2 m2|J M>, doubled, Racah's formula
    if m1 + m2 != M or not tri(j1, j2, J) or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return 0.0
    a, b, c = (j1 + j2 - J)//2, (j1 - j2 + J)//2, (-j1 + j2 + J)//2
    pre = sqrt((J + 1) * f(a) * f(b) * f(c) / f((j1 + j2 + J)//2 + 1))
    pre *= sqrt(f((j1+m1)//2) * f((j1-m1)//2) * f((j2+m2)//2) * f((j2-m2)//2) * f((J+M)//2) * f((J-M)//2))
    s = 0.0
    for z in range(0, j1 + j2 + J + 2):
        d = [z, a - z, (j1 - m1)//2 - z, (j2 + m2)//2 - z, (J - j2 + m1)//2 + z, (J - j1 - m2)//2 + z]
        if min(d) < 0: continue
        p = 1
        for x in d: p *= f(x)
        s += (-1)**z / p
    return pre * s

def delta(a, b, c): return f((a+b-c)//2) * f((a-b+c)//2) * f((-a+b+c)//2) / f((a+b+c)//2 + 1)

def sixj(a, b, c, d, e, g):                      # {a b c; d e g}, doubled, Racah's formula
    if not (tri(a, b, c) and tri(a, e, g) and tri(d, b, g) and tri(d, e, c)): return 0.0
    s = 0.0
    lo = max(a+b+c, a+e+g, d+b+g, d+e+c)//2; hi = min(a+b+d+e, b+c+e+g, c+a+g+d)//2
    for t in range(lo, hi + 1):
        s += (-1)**t * f(t + 1) / (f(t - (a+b+c)//2) * f(t - (a+e+g)//2) * f(t - (d+b+g)//2) * f(t - (d+e+c)//2)
                                    * f((a+b+d+e)//2 - t) * f((b+c+e+g)//2 - t) * f((c+a+g+d)//2 - t))
    return s * sqrt(delta(a, b, c) * delta(a, e, g) * delta(d, b, g) * delta(d, e, c))

def ms(j): return range(-j, j + 1, 2)

def run(flip=False):
    random.seed(7)
    cnt = bad = 0
    for e1 in (1, 3, 5, 7):
      for e2 in (1, 3, 5, 7):
        sh = {0: e1, 1: e2}
        for J in range(abs(e1 - e2), e1 + e2 + 1, 2):
          for trial in range(3):
            ks = [k for k in range(0, 2 * max(e1, e2) + 1, 4)]     # even ranks k/2 = 0, 2, 4, ... (doubled k)
            ks += [k for k in range(2, 2 * max(e1, e2) + 1, 4)]    # odd integer ranks too (k/2 odd)
            R = {k: random.uniform(-1, 1) for k in ks}
            r1 = {(k, b, c): random.uniform(-1, 1) for k in ks for b in (0, 1) for c in (0, 1)}
            r2 = {(k, b, c): random.uniform(-1, 1) for k in ks for b in (0, 1) for c in (0, 1)}
            # one-electron states (shell, m); matrix elements of T_q, U_q
            def T(rho, k, q, b, m, c, mc): return cg(sh[c], mc, k, q, sh[b], m) * rho[(k, b, c)] / sqrt(sh[b] + 1)
            def V(b1, m1, b2, m2, b3, m3, b4, m4):   # <b1 m1, b2 m2|V|b3 m3, b4 m4>, ordered electrons
                s = 0.0
                for k in ks:
                    for q in ms(k):
                        s += R[k] * (-1)**((q // 2) if not flip else (k//2 - q//2)) * \
                            T(r1, k, q, b1, m1, b3, m3) * T(r2, k, -q, b2, m2, b4, m4)
                return s
            # (12) J M=J and its swap, as dicts over ordered product states
            M = J
            psi = {}
            for m1 in ms(e1):
                m2 = M - m1
                if abs(m2) > e2: continue
                c = cg(e1, m1, e2, m2, J, M) / sqrt(2)
                psi[(0, m1, 1, m2)] = psi.get((0, m1, 1, m2), 0) + c
                psi[(1, m2, 0, m1)] = psi.get((1, m2, 0, m1), 0) - c
            E = 0.0
            for (a1, n1, a2, n2), x in psi.items():
                for (b1, l1, b2, l2), y in psi.items():
                    E += x * y * (V(a1, n1, a2, n2, b1, l1, b2, l2) + V(a2, n2, a1, n1, b2, l2, b1, l1))
            def gE(b1, b2, b3, b4):
                x1, x2, x3, x4 = sh[b1], sh[b2], sh[b3], sh[b4]
                return sum(R[k] * r1[(k, b1, b3)] * r2[(k, b2, b4)] * (-1)**((x3 + x2 + J)//2) *
                           sixj(x1, x2, J, x4, x3, k) for k in ks)
            sig = (-1)**(e1 + e2 + (e1 + e2 + J)//2)
            Ef = gE(0, 1, 0, 1) + gE(1, 0, 1, 0) - sig * (gE(0, 1, 1, 0) + gE(1, 0, 0, 1))
            cnt += 1
            if abs(E - Ef) > 1e-9 * max(1, abs(E)): bad += 1
    return cnt, bad

cnt, bad = run()
print(f"{cnt} cases, coulomb_jj_edmonds bad: {bad}")
cnt2, bad2 = run(flip=True)
print(f"control (scalar product with (-1)^(k/2-q) instead of (-1)^q, odd ranks differ): bad {bad2} of {cnt2}")
assert bad == 0
