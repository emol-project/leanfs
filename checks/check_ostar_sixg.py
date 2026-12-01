"""The 6-Gamma (recoupling) matrix of three U of O*, in the Lean couplings (LeanFS: OStarU `DUs`, `DUt`, `DUE`;
general theorems `real_sixj`, `sixj_unitary`, `tree_gauge`).

Hom(U, U (x) U (x) U) has two bases of trees, made from the Lean maps (SU(2) parentage separation):
  left  L_(J r s) : X_U -> X_J (x) U -> (U (x) U) (x) U,  b^(U U -> J)_r (`DUs 3`),
        b^(J U -> U)_s = swap o b^(U J -> U)_s;
  right R_(J r s) : X_U -> U (x) X_J -> U (x) (U (x) U),  b^(U J -> U)_s (`DUs`, `DUt`, `DUE`), b^(U U -> J)_r.
Checks:
  1. the Lean separations are orthogonal for the Hermitian forms (`hStd`; the Gram matrices of each multiplicity
     block are diagonal), so the orthonormal gauge only rescales the Lean maps (signs kept);
  2. the tree maps are 11 = dim Hom(U, U^3) per side; the 6-Gamma matrix F (R_j = sum_i L_i F_ij) is real
     (`real_sixj`) and orthogonal (`sixj_unitary`);
  3. the table of F in the Lean conventions, entries recognized as +-sqrt(p/q);
  4. convention independence (`tree_gauge`): after random orthogonal re-gauges within the multiplicity blocks,
     the entries change but the block norms ||F_(J, J')||^2 do not.
Standard library only. Imports check_ostar.py and check_ostar_cfp.py (output hidden).
"""
import contextlib
import io
import math
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    import check_ostar as O
    import check_ostar_cfp as Q

random.seed(11)
mm, kron, inverse, ident, dag, add, scal = O.matmul, O.kron, O.inverse, O.ident, Q.dag, Q.add, Q.scal
hU = Q.h_ch('u')


def swapP(d1, d2):
    """X1 (x) X2 -> X2 (x) X1 (permutation matrix)."""
    P = Q.zeros(d1 * d2, d1 * d2)
    for i in range(d1):
        for j in range(d2):
            P[j * d1 + i][i * d2 + j] = 1
    return P


def b_UE():
    """b maps of U (x) E from the a maps of `DUE` (the inverse of the total map)."""
    A = O.aUE()
    Ti = inverse(sum((a for _, a in A), []))
    out, c = [], 0
    for x, a in A:
        k = len(a)
        out.append((x, [row[c:c + k] for row in Ti]))
        c += k
    return out


def couplings_UJ(J):
    """Lean b maps X_x -> U (x) X_J (only the target U is used)."""
    if J == 'e':
        return [b for x, b in b_UE() if x == 'u']
    m = O.SPIN[J]
    maps = O.DUt(m) if J in O.TWIST else O.DUs(m)
    return [b for _, x, b in maps if x == 'u']


def herm_gram(H, hx, bs):
    """M_rs with H(b_r u, b_s w) = M_rs h(u, w) (u = w = first basis vector; checked by `cfp` script in general)."""
    e = [1] + [0] * (len(bs[0][0]) - 1)
    return [[Q.herm(H, Q.mv(br, e), Q.mv(bs_, e)) / Q.herm(hx, e, e) for bs_ in bs] for br in bs]


def orthonormal(H, x, bs, stats):
    M = herm_gram(H, Q.h_ch(x), bs)
    off = max((abs(M[i][j]) for i in range(len(M)) for j in range(len(M)) if i != j), default=0)
    stats['off'] = max(stats['off'], off)
    return [scal(1 / math.sqrt(M[r][r].real), b) for r, b in enumerate(bs)]


stats = {'off': 0}
UU = {}
for lab, x, b in O.DUs(3):
    UU.setdefault(x, []).append(b)
H2 = kron(hU, hU)
UU = {x: orthonormal(H2, x, bs, stats) for x, bs in UU.items()}
UJ = {}
for J in UU:
    bs = couplings_UJ(J)
    if bs:
        UJ[J] = orthonormal(kron(hU, Q.h_ch(J)), 'u', bs, stats)
print(f"U x U = " + " + ".join(f"{len(v)} {x}" if len(v) > 1 else x for x, v in UU.items())
      + ";  U x J -> U: " + ", ".join(f"{J} {len(v)}" for J, v in UJ.items()))
print("the Lean separations are orthogonal for the Hermitian forms: largest off-diagonal Gram entry "
      f"{stats['off']:.1e}")

I4 = ident(4)
left, right = [], []
for J, bJ in UU.items():
    if J not in UJ:
        continue
    d = O.DIM[J]
    P = swapP(4, d)                        # U (x) X_J -> X_J (x) U
    for r, br in enumerate(bJ):
        for s, bs in enumerate(UJ[J]):
            left.append(((J, r, s), mm(kron(br, I4), mm(P, bs))))
            right.append(((J, r, s), mm(kron(I4, br), bs)))
H3 = kron(hU, kron(hU, hU))
dimHom = round(sum(abs(c) ** 2 for c in [sum(O.chars['u'][g] ** 3 * O.chars['u'][g].conjugate()
                                             for g in range(O.order)) / O.order]) ** 0.5)
print(f"tree maps: left {len(left)}, right {len(right)};  dim Hom(U, U^3) from the characters {dimHom}")


def coef(A, B):
    """<A, B> / h_U: the coefficient of B along the orthonormal tree map A (a scalar times the identity)."""
    Mx = mm(mm(inverse(hU), dag(A)), mm(H3, B))
    c = Mx[0][0]
    return c, Q.maxabs(add(Mx, scal(c, ident(4)), -1))


def sixg(L, R):
    F, dev = [], 0
    for _, a in L:
        row = []
        for _, b in R:
            c, d = coef(a, b)
            dev = max(dev, d)
            row.append(c)
        F.append(row)
    return F, dev


F, sdev = sixg(left, right)
n = len(F)
im = max(abs(v.imag) for row in F for v in row)
Fr = [[v.real for v in row] for row in F]
orth = Q.maxabs(add(mm([list(r) for r in zip(*Fr)], Fr), ident(n), -1))
Lg = Q.maxabs(add([[coef(a, b)[0] for _, b in left] for _, a in left], ident(n), -1))
rec = 0
for j, (_, b) in enumerate(right):
    s = Q.zeros(64, 4)
    for i, (_, a) in enumerate(left):
        s = add(s, scal(Fr[i][j], a))
    rec = max(rec, Q.maxabs(add(s, b, -1)))
print(f"left trees orthonormal dev {Lg:.1e};  F scalar dev {sdev:.1e};  Im F {im:.1e};  F^T F - 1 {orth:.1e};  "
      f"R_j = sum_i L_i F_ij dev {rec:.1e}")


def surd(x):
    if abs(x) < 1e-10:
        return "0"
    q = Fraction(x * x).limit_denominator(2000)
    ok = abs(float(q) - x * x) < 1e-9
    s = "-" if x < 0 else "+"
    txt = f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
    return f"{s}sqrt({txt})" if ok else f"{x:+.6f}"


name = lambda l: f"{l[0]}{l[1] + 1}{l[2] + 1}" if (len(UU[l[0]]) > 1 or len(UJ[l[0]]) > 1) else l[0]
print("6-Gamma matrix F (rows: left (J r s) = ((U U)_J^r U)_U^s, columns: right (U (U U)_J^r)_U^s), Lean couplings:")
labs = [name(l) for l, _ in left]
print("        " + " ".join(f"{t:>11s}" for t in labs))
for (l, _), row in zip(left, Fr):
    print(f"{name(l):>7s} " + " ".join(f"{surd(v):>11s}" for v in row))
all_surd = all(surd(v).startswith(("+s", "-s")) or surd(v) == "0" for row in Fr for v in row)
print(f"all entries are +-sqrt(rational) (denominator <= 2000): {all_surd}")


def block_norms(F_, L, R):
    out = {}
    for i, (li, _) in enumerate(L):
        for j, (lj, _) in enumerate(R):
            out[(li[0], lj[0])] = out.get((li[0], lj[0]), 0) + F_[i][j] ** 2
    return out


def regauge(T):
    """Random orthogonal rotations within each multiplicity block of the couplings (any real orthonormal gauge)."""
    out = {}
    for x, bs in T.items():
        if len(bs) == 1:
            out[x] = [scal(random.choice((1, -1)), bs[0])]
        else:
            th = random.uniform(0, 2 * math.pi)
            c, s = math.cos(th), math.sin(th)
            out[x] = [add(scal(c, bs[0]), scal(s, bs[1])), add(scal(-s, bs[0]), scal(c, bs[1]))]
    return out


bn = block_norms(Fr, left, right)
UU2, UJ2 = regauge(UU), regauge(UJ)
left2, right2 = [], []
for J, bJ in UU2.items():
    if J not in UJ2:
        continue
    P = swapP(4, O.DIM[J])
    for r, br in enumerate(bJ):
        for s, bs in enumerate(UJ2[J]):
            left2.append(((J, r, s), mm(kron(br, I4), mm(P, bs))))
            right2.append(((J, r, s), mm(kron(I4, br), bs)))
F2, _ = sixg(left2, right2)
F2r = [[v.real for v in row] for row in F2]
bn2 = block_norms(F2r, left2, right2)
chg = max(abs(a - b) for ra, rb in zip(Fr, F2r) for a, b in zip(ra, rb))
inv = max(abs(bn[k] - bn2[k]) for k in bn)
print(f"random orthonormal re-gauge: entries change by up to {chg:.3f};  block norms change by {inv:.1e} "
      f"(convention independent)")
print("block norms ||F_(J, J')||^2 (rows J left, columns J' right):")
Js = list(dict.fromkeys(l[0] for l, _ in left))
print("      " + " ".join(f"{J:>8s}" for J in Js))
for J in Js:
    print(f"{J:>5s} " + " ".join(f"{str(Fraction(bn[(J, K)]).limit_denominator(2000)):>8s}" for K in Js))
