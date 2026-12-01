# Linear molecules: the couplings of LinCoupling / LinSys against SU(2) Clebsch-Gordan coefficients (standard library).
# The channels are embedded into spins as in Damhus-Harnung-Schaffer III (Theor. Chim. Acta 65, 389 (1984)), choice (i)
# (the hierarchy D_inf* > C_inf*, "3-Gamma symbols are normalized 3-j symbols"), with the primary j-values of their
# Table 1:  0+ = A1 -> |0 0>,  0- = A2 -> i |1 0>,  E_m (m = 2 lambda) -> e0 = |lambda lambda>, e1 = |lambda -lambda>.
# The factor i on A2 is Lean's: time reversal acts on 0- by complex conjugation (DHS use |1 0> and no time reversal).
# For every triple (x, y, z) the Lean intertwiner bMap x y z : X z -> X x (x) X y (written out below from the Lean
# definitions) is compared with the projection of the CG coupling <jx mx jy my|jz mz> onto the embedded subspace:
# they must agree up to one constant c(x, y, z), the same for all basis vectors of z. The phase of c is printed; it is
# +1 throughout (Lean's couplings are the Condon-Shortley ones, with the exchange sign where Lean swaps the factors).
# Also the invariant form B of E_m (LinForms.B_e) against the SU(2) form <j m j -m|0 0>.
# Controls: the sign of bGt changed, and 0- without the factor i, must fail.
# Usage: python3 check_linear.py
from math import factorial as fa, sqrt
import cmath

def cg(j1, m1, j2, m2, J, M):            # doubled angular momenta, Condon-Shortley (Racah's formula)
    if m1 + m2 != M or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (J + M) % 2: return 0.0
    if (j1 + j2 + J) % 2 or J > j1 + j2 or J < abs(j1 - j2): return 0.0
    a = (j1 + j2 - J) // 2
    pre = sqrt((J + 1) * fa(a) * fa((j1 - j2 + J) // 2) * fa((-j1 + j2 + J) // 2) / fa((j1 + j2 + J) // 2 + 1))
    pre *= sqrt(fa((j1 + m1) // 2) * fa((j1 - m1) // 2) * fa((j2 + m2) // 2) * fa((j2 - m2) // 2)
                * fa((J + M) // 2) * fa((J - M) // 2))
    s = 0.0
    for z in range(0, a + 1):
        d = [z, a - z, (j1 - m1) // 2 - z, (j2 + m2) // 2 - z, (J - j2 + m1) // 2 + z, (J - j1 - m2) // 2 + z]
        if min(d) < 0: continue
        p = 1
        for x in d: p *= fa(x)
        s += (-1) ** z / p
    return pre * s

# channels: ('p',) = 0+, ('m',) = 0-, ('e', m) = E_m (m >= 1)
def emb(ch, a1=1j):
    """Doubled j and the embedded basis vectors {doubled M: coefficient}."""
    if ch[0] == 'p': return 0, [{0: 1}]
    if ch[0] == 'm': return 2, [{0: a1}]
    m = ch[1]
    return m, [{m: 1}, {-m: 1}]

def chans(x, y):
    if x[0] == 'p': return [y]
    if y[0] == 'p': return [x]
    if x[0] == 'm' and y[0] == 'm': return [('p',)]
    if x[0] == 'm': return [y]
    if y[0] == 'm': return [x]
    m, n = x[1], y[1]
    return [('e', m + n), ('p',), ('m',)] if m == n else [('e', m + n), ('e', abs(m - n))]

def bmap(x, y, z, sgn_bgt=1):
    """Lean's bMap x y z on the basis of z: a list of tensors {(a, b): coeff}, a, b basis indices of x, y."""
    I = 1j
    if x[0] == 'p': return [{(0, i): 1} for i in range(len(emb(z)[1]))]          # 1 (x) v
    if y[0] == 'p': return [{(i, 0): 1} for i in range(len(emb(z)[1]))]          # swap of 1 (x) v
    if x[0] == 'm' and y[0] == 'm': return [{(0, 0): 1}]                          # bMM
    if x[0] == 'm': return [{(0, 0): I}, {(0, 1): -I}]                            # bMS: 1 (x) (i e0), 1 (x) (-i e1)
    if y[0] == 'm': return [{(0, 0): -I}, {(1, 0): I}]                            # -(swap of bMS)
    m, n = x[1], y[1]
    if z[0] == 'p': return [{(0, 1): 1, (1, 0): (-1) ** m}]                       # sP
    if z[0] == 'm': return [{(0, 1): I, (1, 0): -I * (-1) ** m}]                  # sM
    if z[1] == m + n: return [{(0, 0): 1}, {(1, 1): 1}]                           # bSum
    if m > n: return [{(0, 1): 1}, {(1, 0): sgn_bgt * (-1) ** n}]                 # bGt n
    s = (-1) ** m                                                                 # (-1)^(k+1) * swap of bGt k
    return [{(1, 0): s}, {(0, 1): s * sgn_bgt * (-1) ** m}]

def to_su2(x, y, t, a1=1j):
    jx, bx = emb(x, a1); jy, by = emb(y, a1)
    out = {}
    for (a, b), c in t.items():
        for mx, u in bx[a].items():
            for my, w in by[b].items():
                out[(mx, my)] = out.get((mx, my), 0) + c * u * w
    return out

def ref(x, y, z, a1=1j):
    jx, bx = emb(x, a1); jy, by = emb(y, a1); jz, bz = emb(z, a1)
    allowed = {(mx, my) for v in bx for mx in v for w in by for my in w}
    res = []
    for v in bz:
        out = {}
        for mz, c in v.items():
            for (mx, my) in allowed:
                g = cg(jx, mx, jy, my, jz, mz)
                if g: out[(mx, my)] = out.get((mx, my), 0) + c * g
        res.append(out)
    return res

def ratio(x, y, z, sgn_bgt=1, a1=1j):
    """The constant c with Lean = c * reference, or None if there is none."""
    L = [to_su2(x, y, t, a1) for t in bmap(x, y, z, sgn_bgt)]
    R = ref(x, y, z, a1)
    c = None
    for l, r in zip(L, R):
        keys = set(l) | set(r)
        for k in keys:
            lv, rv = l.get(k, 0), r.get(k, 0)
            if abs(rv) < 1e-12:
                if abs(lv) > 1e-12: return None
                continue
            q = lv / rv
            if c is None: c = q
            elif abs(q - c) > 1e-9: return None
    return c

def phase(c):
    a = cmath.phase(c) / cmath.pi
    names = {0.0: '+1', 1.0: '-1', -1.0: '-1', 0.5: '+i', -0.5: '-i'}
    return names.get(round(a, 6), f'exp(i pi {a:.3f})')

chs = [('p',), ('m',)] + [('e', m) for m in range(1, 8)]
def name(c): return {'p': '0+', 'm': '0-'}.get(c[0], f'E{c[1]}' if c[0] == 'e' else '?')

tot = bad = 0
phases = {}
for x in chs:
    for y in chs:
        for z in chans(x, y):
            tot += 1
            c = ratio(x, y, z)
            if c is None:
                bad += 1
                print("mismatch", name(x), name(y), name(z))
                continue
            kind = (x[0], y[0], z[0] if z[0] != 'e' else ('sum' if x[0] == y[0] == 'e' and z[1] == x[1] + y[1]
                    else ('dif' if x[0] == y[0] == 'e' else 'e')))
            if kind[2] == 'dif':     # the swap of the factors: expect (-1)^(jx + jy - jz) = (-1)^min(m, n) for m < n
                kind = kind + ('m>n' if x[1] > y[1] else ('m<n, min even' if min(x[1], y[1]) % 2 == 0
                               else 'm<n, min odd'),)
            phases.setdefault(kind, set()).add(phase(c))
print(f"{tot} triples (channels 0+, 0-, E_1..E_7), Lean couplings = c * CG projection: bad {bad}")
for k in sorted(phases, key=str):
    print("  phase of c for", k, ":", sorted(phases[k]))

# the invariant form of E_m against <j m j -m|0 0>
fbad = 0
for m in range(1, 9):
    lean = {(0, 1): 0.5, (1, 0): (-1) ** m / 2}                                  # LinForms.B_e
    r = {(0, 1): cg(m, m, m, -m, 0, 0), (1, 0): cg(m, -m, m, m, 0, 0)}
    if abs(lean[(1, 0)] / lean[(0, 1)] - r[(1, 0)] / r[(0, 1)]) > 1e-12: fbad += 1
print("form B of E_m (m = 1..8) against <j m j -m|0 0>: bad", fbad)

# time reversal: Lean's T on the channels (cE: T e0 = e1, T e1 = (-1)^m e0; 0+, 0-: complex conjugation) against
# the textbook T |j m> = (-1)^(j-m) |j -m> (antilinear) on the embedded vectors
def T_su2(j, v):
    return {-mm: ((-1) ** ((j - mm) // 2)) * c.conjugate() for mm, c in v.items()}

def T_lean(ch, i):
    """Lean's T on basis vector i of the channel, as {index: coefficient}."""
    if ch[0] == 'e': return {1: 1} if i == 0 else {0: (-1) ** ch[1]}
    return {0: 1}

def T_ok(ch, a1=1j):
    j, b = emb(ch, a1)
    for i, v in enumerate(b):
        lhs = T_su2(j, {mm: complex(c) for mm, c in v.items()})
        rhs = {}
        for k, c in T_lean(ch, i).items():
            for mm, w in b[k].items(): rhs[mm] = rhs.get(mm, 0) + c * w
        if any(abs(lhs.get(mm, 0) - rhs.get(mm, 0)) > 1e-12 for mm in set(lhs) | set(rhs)): return False
    return True

tbad = sum(1 for ch in chs if not T_ok(ch))
print("time reversal on the embedded channels against T|j m> = (-1)^(j-m) |j -m>: bad", tbad)

# controls
c1 = sum(1 for x in chs for y in chs for z in chans(x, y) if ratio(x, y, z, sgn_bgt=-1) is None)
c2 = sum(1 for ch in chs if not T_ok(ch, a1=1))
print(f"control: bGt with the opposite sign, bad triples {c1};  0- as |1 0> without the factor i, "
      f"channels with the wrong T {c2}")
allplus = all(p == {'+1'} for p in phases.values())
print("all constants c are +1:", allplus)
assert bad == 0 and fbad == 0 and tbad == 0 and c1 > 0 and c2 > 0 and allplus
