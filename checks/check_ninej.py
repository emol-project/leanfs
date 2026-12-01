# The 9j of SU(2) as proved in Lean (NineSU2.nine_sixj) against the standard 9j symbol.
# nine_sixj: the 9-Γ = (μ ratio of the two trees) √((x+1)(z+1)(x'+1)(z'+1)) S, with the double sum
#   S = Σ_y Σ_w (-1)^((x+e3+e4+u)/2 + (x'+e2+e4+u)/2 + (e2+e3-w)/2) (y+1)(w+1)
#         {x e3 y; e4 u z} {e1 e2 x; e3 y w} {e1 e3 x'; e2 y w} {x' e2 y; e4 u z'}
# over the y, w allowed by the couplings. Here: S = {e1 e2 x; e3 e4 z; x' z' u} (the standard single sum,
# Edmonds (6.4.3)), so the Lean 9-Γ is the unitary recoupling coefficient up to the norms μ of the couplings.
# Also: symmetry and orthogonality of the 9j, and two controls that must fail. Doubled angular momenta.
from fractions import Fraction as Q
from math import factorial as f, sqrt
import itertools, sys

def tri(a, b, c): return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b
def D(a, b, c): return Q(f((a+b-c)//2) * f((a-b+c)//2) * f((-a+b+c)//2), f((a+b+c)//2 + 1))

SIX = {}
def sixj(a, b, c, d, e, g):  # {a b c; d e g} by Racah's formula, 0 unless all triangles hold
    k0 = (a, b, c, d, e, g)
    if k0 in SIX: return SIX[k0]
    if not (tri(a, b, c) and tri(a, e, g) and tri(d, b, g) and tri(d, e, c)):
        SIX[k0] = 0.0; return 0.0
    t = [(a+b+c)//2, (a+e+g)//2, (d+b+g)//2, (d+e+c)//2]; u = [(a+b+d+e)//2, (a+c+d+g)//2, (b+c+e+g)//2]
    s = sum(Q((-1)**k * f(k+1), f(k-t[0]) * f(k-t[1]) * f(k-t[2]) * f(k-t[3]) * f(u[0]-k) * f(u[1]-k) * f(u[2]-k))
            for k in range(max(t), min(u) + 1))
    r = float(s) * sqrt(D(a, b, c) * D(a, e, g) * D(d, b, g) * D(d, e, c))
    SIX[k0] = r
    return r

def ninej(a, b, c, d, e, g, h, i, j):  # {a b c; d e g; h i j}, Edmonds (6.4.3)
    return sum((-1)**k * (k + 1) * sixj(a, d, h, i, j, k) * sixj(b, e, i, d, k, g) * sixj(c, g, j, k, a, b)
               for k in range(0, 2 * max(a, b, c, d, e, g, h, i, j) + 1))

def lean_sum(e1, e2, e3, e4, x, z, x2, z2, u, sign=True, wweight=True):
    s = 0.0
    for y in range(0, e1 + e2 + e3 + 1):
        if not (tri(x2, e2, y) and tri(y, e4, u) and tri(x, e3, y)): continue
        for w in range(0, e2 + e3 + 1):
            if not (tri(e2, e3, w) and tri(e1, w, y)): continue
            l = (e2 + e3 - w) // 2
            sg = (-1)**((x + e3 + e4 + u)//2 + (x2 + e2 + e4 + u)//2 + (l if sign else 0))
            s += (sg * (y + 1) * ((w + 1) if wweight else 1) * sixj(x, e3, y, e4, u, z) * sixj(e1, e2, x, e3, y, w)
                  * sixj(e1, e3, x2, e2, y, w) * sixj(x2, e2, y, e4, u, z2))
    return s

E = 4  # spins of the four factors: 0, 1/2, ..., 2
cnt = bad = bad_sign = bad_w = nonzero = 0
worst = 0.0
for e1, e2, e3, e4 in itertools.product(range(E + 1), repeat=4):
    for x in range(abs(e1 - e2), e1 + e2 + 1, 2):
        for z in range(abs(e3 - e4), e3 + e4 + 1, 2):
            for x2 in range(abs(e1 - e3), e1 + e3 + 1, 2):
                for z2 in range(abs(e2 - e4), e2 + e4 + 1, 2):
                    for u in range(abs(x - z), x + z + 1, 2):
                        if not tri(x2, z2, u): continue
                        ref = ninej(e1, e2, x, e3, e4, z, x2, z2, u)
                        val = lean_sum(e1, e2, e3, e4, x, z, x2, z2, u)
                        d = abs(val - ref); worst = max(worst, d)
                        cnt += 1; bad += d > 1e-10; nonzero += abs(ref) > 1e-12
                        bad_sign += abs(lean_sum(e1, e2, e3, e4, x, z, x2, z2, u, sign=False) - ref) > 1e-10
                        bad_w += abs(lean_sum(e1, e2, e3, e4, x, z, x2, z2, u, wweight=False) - ref) > 1e-10
print(f"nine_sixj double sum = standard 9j: cases {cnt} (nonzero {nonzero}), bad {bad}, max diff {worst:.1e}")
print(f"control (no exchange sign (-1)^((e2+e3-w)/2)): bad {bad_sign}")
print(f"control (no weight (w+1)): bad {bad_w}")

# symmetry of the 9j (as a check of ninej): transposition and exchange of two rows (phase (-1)^(sum/2))
sym = 0
for a, b, c, d, e, g, h, i, j in [(1, 1, 2, 1, 1, 0, 2, 2, 2), (2, 1, 1, 1, 2, 3, 3, 3, 4), (3, 2, 1, 1, 2, 3, 2, 4, 2),
                                  (4, 2, 2, 3, 1, 4, 3, 3, 2), (2, 2, 4, 2, 2, 2, 4, 2, 4)]:
    v = ninej(a, b, c, d, e, g, h, i, j)
    s9 = (a + b + c + d + e + g + h + i + j) // 2
    sym += abs(v - ninej(a, d, h, b, e, i, c, g, j)) > 1e-12
    sym += abs(v - (-1)**s9 * ninej(d, e, g, a, b, c, h, i, j)) > 1e-12
print("symmetry of the 9j: bad", sym)

# orthogonality: Σ_{x',z'} (x+1)(z+1)(x'+1)(z'+1) 9j(x z) 9j(xb zb) = δ  for fixed e1..e4, u
orth = 0
for e1, e2, e3, e4 in [(1, 1, 1, 1), (2, 1, 3, 2), (2, 2, 2, 2), (3, 1, 2, 4)]:
    for u in range(0, e1 + e2 + e3 + e4 + 1, 2 if (e1 + e2 + e3 + e4) % 2 == 0 else 1):
        if (e1 + e2 + e3 + e4 + u) % 2: continue
        A = [(x, z) for x in range(abs(e1 - e2), e1 + e2 + 1, 2) for z in range(abs(e3 - e4), e3 + e4 + 1, 2)
             if tri(x, z, u)]
        B = [(x, z) for x in range(abs(e1 - e3), e1 + e3 + 1, 2) for z in range(abs(e2 - e4), e2 + e4 + 1, 2)
             if tri(x, z, u)]
        for (x, z), (xb, zb) in itertools.product(A, A):
            s = sum((x + 1) * (z + 1) * (x2 + 1) * (z2 + 1) * lean_sum(e1, e2, e3, e4, x, z, x2, z2, u)
                    * lean_sum(e1, e2, e3, e4, xb, zb, x2, z2, u) for x2, z2 in B)
            orth += abs(s - ((x, z) == (xb, zb))) > 1e-10
print("orthogonality of the Lean double sum (unitary recoupling): bad", orth)

ok = bad == 0 and bad_sign > 0 and bad_w > 0 and sym == 0 and orth == 0
print("all checks passed" if ok else "FAILED")
sys.exit(0 if ok else 1)
