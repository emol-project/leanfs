# J4b check: coulomb_two_shell_sixj for one electron in each of two shells (j1 j2 J), n = 0.
# The Lean formula, with the one-electron coefficients c of ncsf_left / ncsf_right
# (cfp^2 = nu(e,0;e), X_L, X_R by recL_sixj / recR_sixj, the sign (-1)^k), is compared with the
# antisymmetrized two-electron energy 2 [Gbar(12,12) - s Gbar(12,21)], where Gbar = sum R r r Yhat is the
# normalized pair matrix and s is the swap sign of the Lean couplings, read from racahV directly.
# Usage: python3 check_two_shell_coulomb.py check_6j.py
import sys, random
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_6j.py')).read(); exec(src[:src.index("cnt=bad=0")])
from math import sqrt, isclose

def lab(a, b, c): return tri(a, b, c)          # Lab a b c is inhabited
def nu(m, J0, J): return mu(m, J0, J)**2 * (J + 1) / ((m + 1) * (J0 + 1))
def kapL(e, x, y, x2, z0, z):                   # recL_sixj
    return (-1)**((e + x + y + z)//2) * sqrt((x2 + 1)*(z0 + 1)) * sixj(e, x, x2, y, z, z0) * \
        mu(x, y, z0)*mu(e, z0, z)/(mu(x2, y, z)*mu(e, x, x2))
def kapR(e, x, y, y2, z0, z):                   # recR_sixj
    return (-1)**((e + x + y2 + z0)//2) * sqrt((y2 + 1)*(z0 + 1)) * sixj(e, y, y2, x, z, z0) * \
        mu(x, y, z0)*mu(e, z0, z)/(mu(x, y2, z)*mu(e, y, y2))
def yhat(k, x1, x2, x3, x4, pi):                # yHat
    return (-1)**((k + x1 + x4 + pi)//2) * sqrt((x1 + 1)*(x2 + 1)/(k + 1)) * sixj(x1, x2, pi, x4, x3, k) * \
        mu(k, k, 0)/(mu(k, x3, x1)*mu(k, x4, x2))
def swap_sign(n1, n2, N):                       # coup(n2,n1).a o P = s coup(n1,n2).a
    p = P(n1, n2, N); ss = set()
    for q in range(N + 1):
        for a in range(n1 + 1):
            for b in range(n2 + 1):
                u, v = R(n1, n2, p, q, a, b), R(n2, n1, p, q, b, a)
                if u != 0: ss.add(v/u)
    assert len(ss) == 1, ss
    return float(ss.pop())

random.seed(1)
cnt = bad = sbad = jbad = 0
for e1 in (1, 3, 5, 7):
  for e2 in (1, 3, 5, 7):
    sh = {0: e1, 1: e2}
    cE, cF = random.choice((1, -1))*sqrt(nu(e1, 0, e1)), random.choice((1, -1))*sqrt(nu(e2, 0, e2))
    for J in range(abs(e1 - e2), e1 + e2 + 1, 2):
      Q12 = nu(e1, e2, J)
      # c2: the second orbital y of the pair is added to the vacuum; c1: then x.
      c2 = {0: sqrt(nu(e1, 0, e1))/sqrt(nu(0, 0, 0))*cE*kapL(e1, 0, 0, e1, 0, e1),
            1: sqrt(nu(0, e2, e2))/sqrt(nu(0, 0, 0))*cF*kapR(e2, 0, 0, e2, 0, e2)}
      c1 = {0: sqrt(Q12)/sqrt(nu(0, e2, e2))*cE*kapL(e1, 0, e2, e1, e2, J),         # x in shell 1, after y in 2
            1: sqrt(Q12)/sqrt(nu(e1, 0, e1))*(-1)*cF*kapR(e2, e1, 0, e2, e1, J)}   # x in shell 2, after y in 1
      pairs = [(0, 1), (1, 0)]
      def chat(bx, by):
          x, y = sh[bx], sh[by]
          return c1[bx]*c2[by]*sqrt(y + 1)*sixj(x, y, J, 0, J, y)/(mu(x, y, J)*mu(y, 0, y))
      for trial in range(6):
        sym = trial < 3     # trials 3-5: R not symmetric (coulomb_jj holds for any R)
        ks = list(range(0, 2*max(e1, e2) + 1, 2))
        Rv = {}
        for k in ks:
          for b in [(i, j, l, m) for i in (0, 1) for j in (0, 1) for l in (0, 1) for m in (0, 1)]:
            if sym and (b[1], b[0], b[3], b[2], k) in Rv: Rv[b + (k,)] = Rv[(b[1], b[0], b[3], b[2], k)]
            else: Rv[b + (k,)] = random.uniform(-1, 1)
        rho = {(k, b, bp): random.uniform(-1, 1) for k in ks for b in (0, 1) for bp in (0, 1)}
        def B(i, j):   # sum_a R sum r1 r2 yHat between the pairs i = (b1,b2), j = (b3,b4)
            (b1, b2), (b3, b4) = i, j
            x1, x2, x3, x4 = sh[b1], sh[b2], sh[b3], sh[b4]
            return sum(Rv[(b1, b2, b3, b4, k)]*rho[(k, b1, b3)]*rho[(k, b2, b4)]*yhat(k, x1, x2, x3, x4, J)
                       for k in ks if lab(k, x3, x1) and lab(k, x4, x2))
        Ef = 0.0
        for i in pairs:
          for j in pairs:
            x3, x4 = sh[j[0]], sh[j[1]]
            sgn = (-1)**((sh[i[0]] + sh[i[1]] + J)//2 + (x3 + x4 + J)//2)
            Ef += B(i, j)*sgn*(J + 1)*1*(x3 + 1)*(x4 + 1)/(J + 1)*chat(*i)*chat(*j)
        sig = (-1)**(e1 + e2 + (e1 + e2 + J)//2)     # coulomb_jj
        Ej = B((0, 1), (0, 1)) + B((1, 0), (1, 0)) - sig*(B((0, 1), (1, 0)) + B((1, 0), (0, 1)))
        jbad += not isclose(Ef, Ej, rel_tol=1e-9, abs_tol=1e-12)
        if not sym: continue
        s = swap_sign(e1, e2, J)
        sbad += s != (-1)**P(e1, e2, J)
        Ee = 2*(B((0, 1), (0, 1)) - s*B((0, 1), (1, 0)))
        cnt += 1; bad += not isclose(Ef, Ee, rel_tol=1e-9, abs_tol=1e-12)
print(cnt, "cases,", bad, "bad; swap sign (-1)^((e1+e2-J)/2) deviations:", sbad)
print(2*cnt, "cases (half with R not symmetric), coulomb_jj bad:", jbad)
