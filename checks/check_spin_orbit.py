# Check of spin_orbit (Edmonds (7.1.8)) and of the closed form of <j||C^k||j'> (standard library only).
# Doubled angular momenta: a = 2l, x = 2j (j = l +- 1/2), K = 2k (k integer).
# (1) brute force: t on the orbital part with Edmonds' element rho (<l m|t_q|l' m'> = <l' m' k q|l m> rho/sqrt(2l+1)),
#     lifted to l x s and projected with Clebsch-Gordan coefficients onto j, j'. Its matrix is compared with
#     <j' m' k q|j m> rho_j / sqrt(2j+1), rho_j = (-1)^E sqrt((x+1)(x'+1)) {K a' a; 1 x x'} rho (spin_orbit).
# (2) rho_j / rho against Edmonds (7.1.8): (-1)^(l+s+j'+k) sqrt((2j+1)(2j'+1)) {l j s; j' l' k}.
# (3) with <l||C^k||l'> = (-1)^l sqrt((2l+1)(2l'+1)) (l k l'; 0 0 0): <j||C^k||j'> =
#     (-1)^(j+1/2) sqrt((2j+1)(2j'+1)) (j j' k; -1/2 1/2 0) [l + k + l' even] (Grant, Relativistic Quantum Theory of
#     Atoms and Molecules, 2007). For j = j' = 1/2, k = 0 this is <s||1||s> = +sqrt 2, Edmonds' element of the identity.
#     Control: with (-1)^(j-1/2) (j k j'; 1/2 0 -1/2) instead, the sign is wrong.
# Usage: python3 check_spin_orbit.py
from math import factorial as fa, sqrt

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
        for v in d: p *= fa(v)
        s += (-1)**z / p
    return pre * s

def threej(j1, j2, j3, m1, m2, m3):            # Edmonds (3.7.3)
    return (-1)**((j1 - j2 - m3)//2) / sqrt(j3 + 1) * cg(j1, m1, j2, m2, j3, -m3)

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

def factor(K, a, a2, x, x2):                    # spin_orbit: rho_j / rho_l
    E = (K + a2 - a)//2 + (K + a2 + 1 + x)//2 + (K + x2 - x)//2
    return (-1)**E * sqrt((x + 1) * (x2 + 1)) * sixj(K, a2, a, 1, x, x2)

cnt = bad1 = bad2 = bad3 = badw = 0
for a in range(0, 9, 2):
  for a2 in range(0, 9, 2):
    for K in range(0, 9, 2):
      if not tri(K, a2, a): continue
      for x in (a - 1, a + 1):
        if x < 0: continue
        for x2 in (a2 - 1, a2 + 1):
          if x2 < 0 or not tri(K, x2, x): continue
          cnt += 1
          rho = 0.7
          f = factor(K, a, a2, x, x2)
          # (1) brute force
          for mj in ms(x):
            for mj2 in ms(x2):
              q = mj - mj2
              if abs(q) > K: continue
              s = 0.0
              for ss in (-1, 1):
                ml, ml2 = mj - ss, mj2 - ss
                if abs(ml) > a or abs(ml2) > a2: continue
                s += cg(a, ml, 1, ss, x, mj) * cg(a2, ml2, 1, ss, x2, mj2) * \
                    cg(a2, ml2, K, q, a, ml) * rho / sqrt(a + 1)
              want = cg(x2, mj2, K, q, x, mj) * f * rho / sqrt(x + 1)
              if abs(s - want) > 1e-10: bad1 += 1
          # (2) Edmonds (7.1.8)
          g = (-1)**((a + 1 + x2 + K)//2) * sqrt((x + 1) * (x2 + 1)) * sixj(a, x, 1, x2, a2, K)
          if abs(f - g) > 1e-10: bad2 += 1
          # (3) closed form of C^k
          cl = (-1)**(a//2) * sqrt((a + 1) * (a2 + 1)) * threej(a, K, a2, 0, 0, 0)
          par = 1 if ((a + K + a2)//2) % 2 == 0 else 0
          cj = (-1)**((x + 1)//2) * sqrt((x + 1) * (x2 + 1)) * threej(x, x2, K, -1, 1, 0) * par
          if abs(f * cl - cj) > 1e-10: bad3 += 1
          cw = (-1)**((x - 1)//2) * sqrt((x + 1) * (x2 + 1)) * threej(x, K, x2, 1, 0, -1) * par
          if abs(f * cl - cw) > 1e-10: badw += 1
print(f"{cnt} cases (l, l' <= 4, k <= 4): spin_orbit brute force bad {bad1}, Edmonds (7.1.8) bad {bad2}, "
      f"closed form of <j||C^k||j'> bad {bad3}; control with the wrong sign: bad {badw}")
assert bad1 == bad2 == bad3 == 0
