# The 3j symbol in the encoding of LeanFS (stages 216-217, `ThreeJ`), standard library only, exact rationals for the
# squares and floats for the values.
# Doubled angular momenta n1, n2, n3 (j_i = n_i / 2); the projections are encoded as a = j1 - m1, b = j2 - m2,
# c = j3 - m3 (natural numbers, a <= n1, ...). With p = (n1 + n2 - n3) / 2 and q = n3 - c (= J - M for M = -m3),
# `cg n1 n2 p a b q` is Racah's formula for <j1 m1 j2 m2|J M> (`StdBasis.cg`: racahSum * sqrt(racahRad)), and
#   threej n1 n2 n3 a b c = (-1)^E cg n1 n2 p a b (n3 - c) / sqrt(n3 + 1),  E = (n1 + n2 + n3)/2 + n2 + n3 + c,
# which is Edmonds (3.7.3), (-1)^(j1 - j2 - m3) <j1 m1 j2 m2|j3 -m3> / sqrt(2 j3 + 1).
# 1. threej agrees with an independent implementation of Edmonds (3.7.3) (Condon-Shortley CG from the
#    explicit formula with m's) for all n_i <= 6, and with known values ((1 1 0; 0 0 0) = -1/sqrt 3, ...).
# 2. Racah's symmetric form (`threej_racah`): threej = (-1)^E sqrt(Delta(n1 n2 n3) prod_i (j_i + m_i)! (j_i - m_i)!)
#    * racahSum n1 n2 p a b.
# 3. Symmetries: exchange of columns 1, 2 gives (-1)^((n1 + n2 + n3)/2) (`threej_swap12`); reflection m -> -m
#    (a -> n1 - a, ...) gives (-1)^((n1 + n2 + n3)/2) (`threej_neg`); the cyclic permutation leaves it unchanged
#    (`threej_cyc`). Controls: the swap without the sign fails; a wrong phase E (without n2 + n3) fails.
# Usage: python3 check_threej.py
from fractions import Fraction
from math import factorial as fa, sqrt

results = []


def ok(name, cond, info=''):
    results.append(bool(cond))
    print(('ok   ' if cond else 'FAIL ') + name + ('  ' + info if info else ''))


def racahSum(n1, n2, p, a, b):
    s = Fraction(0)
    for z in range(p + 1):
        if z <= a and z + b <= n2 and p + a <= n1 + z and p <= b + z:
            s += Fraction((-1) ** z, fa(z) * fa(p - z) * fa(a - z) * fa(n2 - b - z) * fa(n1 + z - p - a)
                          * fa(b + z - p))
    return s


def racahRad(n1, n2, p, a, b, q):
    num = ((n1 + n2 - 2 * p + 1) * fa(n1 - p) * fa(n2 - p) * fa(p) * fa(n1 + n2 - 2 * p - q) * fa(q) * fa(a)
           * fa(n1 - a) * fa(b) * fa(n2 - b))
    return Fraction(num, fa(n1 + n2 - p + 1))


def cg_lean(n1, n2, p, a, b, q):
    if a + b != p + q:
        return 0.0
    return float(racahSum(n1, n2, p, a, b)) * sqrt(racahRad(n1, n2, p, a, b, q))


def valid(n1, n2, n3, a, b, c):
    return (n3 <= n1 + n2 and n1 <= n2 + n3 and n2 <= n1 + n3 and (n1 + n2 + n3) % 2 == 0 and a <= n1 and b <= n2
            and c <= n3 and 2 * (a + b + c) == n1 + n2 + n3)


def threej_lean(n1, n2, n3, a, b, c, phase=None):
    if not valid(n1, n2, n3, a, b, c):
        return 0.0
    p = (n1 + n2 - n3) // 2
    E = (n1 + n2 + n3) // 2 + n2 + n3 + c if phase is None else phase(n1, n2, n3, a, b, c)
    return (-1) ** E * cg_lean(n1, n2, p, a, b, n3 - c) / sqrt(n3 + 1)


# independent: Edmonds (3.7.3) with the Condon-Shortley CG from the explicit formula in m (check_spin_orbit.py)
def tri(a, b, c):
    return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b


def cg_m(j1, m1, j2, m2, J, M):
    if m1 + m2 != M or not tri(j1, j2, J) or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2:
        return 0.0
    k = (j1 + j2 - J) // 2
    pre = sqrt((J + 1) * fa(k) * fa((j1 - j2 + J) // 2) * fa((-j1 + j2 + J) // 2) / fa((j1 + j2 + J) // 2 + 1))
    pre *= sqrt(fa((j1 + m1) // 2) * fa((j1 - m1) // 2) * fa((j2 + m2) // 2) * fa((j2 - m2) // 2) * fa((J + M) // 2)
                * fa((J - M) // 2))
    s = 0.0
    for z in range(k + 1):
        d = [z, k - z, (j1 - m1) // 2 - z, (j2 + m2) // 2 - z, (J - j2 + m1) // 2 + z, (J - j1 - m2) // 2 + z]
        if min(d) < 0:
            continue
        pr = 1
        for v in d:
            pr *= fa(v)
        s += (-1) ** z / pr
    return pre * s


def threej_m(j1, j2, j3, m1, m2, m3):
    return (-1) ** ((j1 - j2 - m3) // 2) / sqrt(j3 + 1) * cg_m(j1, m1, j2, m2, j3, -m3)


R = 6
cases = [(n1, n2, n3, a, b, c) for n1 in range(R + 1) for n2 in range(R + 1) for n3 in range(R + 1)
         for a in range(n1 + 1) for b in range(n2 + 1) for c in range(n3 + 1) if valid(n1, n2, n3, a, b, c)]

# 1.
dev = max(abs(threej_lean(*t) - threej_m(t[0], t[1], t[2], t[0] - 2 * t[3], t[1] - 2 * t[4], t[2] - 2 * t[5]))
          for t in cases)
known = [((2, 2, 0, 1, 1, 0), -1 / sqrt(3)), ((1, 1, 0, 0, 1, 0), 1 / sqrt(2)), ((2, 2, 2, 1, 1, 1), 0.0),
         ((2, 2, 2, 0, 1, 2), -1 / sqrt(6)), ((4, 2, 2, 2, 1, 1), sqrt(2 / 15))]
kdev = max(abs(threej_lean(*t) - v) for t, v in known)
ok('threej (via cg, Edmonds 3.7.3) = independent 3j, n_i <= 6; known values', dev < 1e-12 and kdev < 1e-12,
   f'{len(cases)} symbols, dev {dev:.1e}, known {kdev:.1e}')
bad = max(abs(threej_lean(*t, phase=lambda n1, n2, n3, a, b, c: (n1 + n2 + n3) // 2 + c)
              - threej_m(t[0], t[1], t[2], t[0] - 2 * t[3], t[1] - 2 * t[4], t[2] - 2 * t[5])) for t in cases)
ok('control: the phase without n2 + n3 fails', bad > 1e-3, f'dev {bad:.2f}')


# 2.
def delta(n1, n2, n3):
    return Fraction(fa((n1 + n2 - n3) // 2) * fa((n1 - n2 + n3) // 2) * fa((-n1 + n2 + n3) // 2),
                    fa((n1 + n2 + n3) // 2 + 1))


dev2 = 0.0
for (n1, n2, n3, a, b, c) in cases:
    p = (n1 + n2 - n3) // 2
    E = (n1 + n2 + n3) // 2 + n2 + n3 + c
    rad = delta(n1, n2, n3) * fa(a) * fa(n1 - a) * fa(b) * fa(n2 - b) * fa(c) * fa(n3 - c)
    v = (-1) ** E * sqrt(rad) * float(racahSum(n1, n2, p, a, b))
    dev2 = max(dev2, abs(v - threej_lean(n1, n2, n3, a, b, c)))
ok("Racah's symmetric form", dev2 < 1e-12, f'dev {dev2:.1e}')

# 3.
d_sw = max(abs(threej_lean(n2, n1, n3, b, a, c) - (-1) ** ((n1 + n2 + n3) // 2) * threej_lean(n1, n2, n3, a, b, c))
           for (n1, n2, n3, a, b, c) in cases)
d_ng = max(abs(threej_lean(n1, n2, n3, n1 - a, n2 - b, n3 - c)
               - (-1) ** ((n1 + n2 + n3) // 2) * threej_lean(n1, n2, n3, a, b, c)) for (n1, n2, n3, a, b, c) in cases)
d_cy = max(abs(threej_lean(n2, n3, n1, b, c, a) - threej_lean(n1, n2, n3, a, b, c)) for (n1, n2, n3, a, b, c) in cases)
ok('symmetries: swap12, m -> -m (sign (-1)^(j1+j2+j3)), cyclic', max(d_sw, d_ng, d_cy) < 1e-12,
   f'devs {d_sw:.1e}, {d_ng:.1e}, {d_cy:.1e}')
d_bad = max(abs(threej_lean(n2, n1, n3, b, a, c) - threej_lean(n1, n2, n3, a, b, c)) for (n1, n2, n3, a, b, c) in cases)
ok('control: the swap without the sign fails', d_bad > 1e-3, f'dev {d_bad:.2f}')

print('all checks passed' if all(results) else 'SOME CHECKS FAILED')
