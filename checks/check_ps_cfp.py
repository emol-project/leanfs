"""The cfp of (u')^3 of Piepho-Schatz against the multiplicity separations of O* (numerical, no Lean).

S. B. Piepho, P. N. Schatz, Group Theory in Spectroscopy (Wiley, 1983), Appendix C.19 (book p. 588): for the
jj configuration (u')^3, u' = U' = Gamma_8 (spin 3/2 restricted to O), the only cfp that are not 1 are
    (u'^2(A1), u' | u'^3 0U') = 1/sqrt6,  (u'^2(E), ...) = -1/sqrt3,  (u'^2(0T2), ...) = -1/sqrt2.
The parent 0T2 is the T2 of wedge^2 U'; the coupling T2 x U' -> U' has multiplicity 2, and the table gives one
number only, so it is written in one multiplicity label of their 3jm (U' U' T2)_r (Table C.12.2, book p. 575,
complex-O basis; built from Butler's 3jm factors, p. 573). Their r = 0 column is marked with the dagger of the
3j phase -1 (antisymmetric under the exchange of the two U', Sect. 10.2), r = 1 is the symmetric one
(law-breaking phase {U'U'T2 1} = 1, Sect. C.11). The bases are those of Table C.6.1 (book p. 559) in terms of
|j m> (Condon-Shortley assumed).

Checks:
  1. the transcribed (U' U' T2)_r, completed by the column exchange with the phase -1 (r = 0) and +1 (r = 1),
     are the SU(2) 3j (3/2 3/2 2) and (3/2 3/2 3) restricted to the T2 of j = 2 and of j = 3 (Table C.6.1),
     entry by entry up to one common factor each (all 48 entries; so r = 0 is the j = 2 = antisymmetric line);
  2. the cfp of (u')^3, computed from Slater-type antisymmetric states of three spin-3/2 electrons: the squares
     by parent are 1/6, 1/3, 1/2 (proportional to the dimensions of the parents A1, E, T2; with the
     normalization sum = 1 of Piepho-Schatz; LeanFS's `OStar.cfp_U` has sum = k + 1, a factor 3 here), against
     the squares of the three values above;
  3. the parent-T2 cfp, as an invariant trilinear form G(t, u, w) = vol(P_t ^ u ^ w) (t the parent, u the
     added electron, w the state of u'^3 paired by the volume form), is antisymmetric in (u, w): it lies on the
     antisymmetric line, the r = 0 of Piepho-Schatz (so their table needs no r = 1 entry, as printed);
  4. in the Lean (= Koster = Griffith) separation of U T2 U (`DUt 2`, from `check_ostar.py`) that line has
     components of size 2/sqrt5 and 1/sqrt5 (tan = 2): the parent-T2 cfp splits into two labels with squares
     2/5 and 1/10 (sum 1/2).
Control: one transcribed entry with its sign changed breaks 1.
Standard library only.
"""
import contextlib
import io
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
with contextlib.redirect_stdout(io.StringIO()):
    import check_ostar as co  # noqa: E402  (rebuilds O* and the Lean separations; its own output is silenced)

TOL = 1e-10
ok_all = True


def check(name, cond):
    global ok_all
    ok_all = ok_all and cond
    print(f"{name}: {cond}")


# ---------------------------------------------------------------- SU(2) 3j (Racah's formula), doubled arguments
def fact(n):
    return math.factorial(n)


def threej(j1, j2, j3, m1, m2, m3):
    """Wigner 3j with all arguments doubled (integers)."""
    if m1 + m2 + m3 != 0:
        return 0.0
    if any(abs(m) > j for m, j in ((m1, j1), (m2, j2), (m3, j3))):
        return 0.0
    if (j1 + m1) % 2 or (j2 + m2) % 2 or (j3 + m3) % 2:
        return 0.0
    if j3 > j1 + j2 or j3 < abs(j1 - j2) or (j1 + j2 + j3) % 2:
        return 0.0
    a = [(j1 + j2 - j3) // 2, (j1 - j2 + j3) // 2, (-j1 + j2 + j3) // 2]
    tri = fact(a[0]) * fact(a[1]) * fact(a[2]) / fact((j1 + j2 + j3) // 2 + 1)
    pre = math.sqrt(tri * fact((j1 + m1) // 2) * fact((j1 - m1) // 2) * fact((j2 + m2) // 2)
                    * fact((j2 - m2) // 2) * fact((j3 + m3) // 2) * fact((j3 - m3) // 2))
    s = 0.0
    for k in range(0, j1 + j2 + j3 + 1):
        d = [k, (j1 + j2 - j3) // 2 - k, (j1 - m1) // 2 - k, (j2 + m2) // 2 - k,
             (j3 - j2 + m1) // 2 + k, (j3 - j1 - m2) // 2 + k]
        if min(d) < 0:
            continue
        s += (-1) ** k / math.prod(fact(x) for x in d)
    return (-1) ** ((j1 - j2 - m3) // 2) * pre * s


# ---------------------------------------------------------------- Piepho-Schatz bases (Table C.6.1)
# vectors over |j m>, keyed by doubled m
r2, r3, r5, r6 = math.sqrt(2), math.sqrt(3), math.sqrt(5), math.sqrt(6)
U = {'nu': {-3: 1.0}, 'mu': {-1: -1.0}, 'lam': {1: 1.0}, 'ka': {3: 1.0}}
UL = ['nu', 'mu', 'lam', 'ka']
T2 = {  # the T2 of j = 2 and of j = 3, components tau = -1, 0, 1
    4: {-1: {-2: 1.0}, 0: {-4: -1 / r2, 4: 1 / r2}, 1: {2: -1.0}},
    6: {-1: {-2: -r5 / (2 * r2), 6: r3 / (2 * r2)}, 0: {-4: -1 / r2, 4: -1 / r2},
        1: {-6: r3 / (2 * r2), 2: -r5 / (2 * r2)}},
}
TAU = [-1, 0, 1]

# Table C.12.2 (U' U' T2): rows (a, b, tau) with the r = 0 and r = 1 values
PS3JM = [
    ('nu', 'nu', -1, 0.0, 1 / (2 * r2)),
    ('nu', 'mu', 0, -1 / (2 * r3), -1 / (2 * r3)),
    ('nu', 'lam', 1, 1 / r6, -1 / (2 * r6)),
    ('mu', 'mu', 1, 0.0, -1 / (2 * r2)),
    ('mu', 'ka', -1, 1 / r6, 1 / (2 * r6)),
    ('lam', 'lam', -1, 0.0, -1 / (2 * r2)),
    ('lam', 'ka', 0, -1 / (2 * r3), 1 / (2 * r3)),
    ('ka', 'ka', 1, 0.0, 1 / (2 * r2)),
]
PHASE = {0: -1, 1: 1}  # the 3j phase of the exchange of the two U' (dagger for r = 0; {U'U'T2 1} = 1)


def ps_tensor(rows, r):
    T = {}
    for a, b, t, v0, v1 in rows:
        v = (v0, v1)[r]
        T[(a, b, t)] = v
        T[(b, a, t)] = PHASE[r] * v
    return T


def su2_tensor(J):
    """The 3j (3/2 3/2 J) in the Piepho-Schatz bases of U' and of the T2 of j = J."""
    T = {}
    for a, b, t in itertools.product(UL, UL, TAU):
        s = 0.0
        for m1, c1 in U[a].items():
            for m2, c2 in U[b].items():
                for m3, c3 in T2[J][t].items():
                    s += c1 * c2 * c3 * threej(3, 3, J, m1, m2, m3)
        T[(a, b, t)] = s
    return T


def proportional(T, S):
    """T = k S on all 48 entries, with one k; returns (bool, k)."""
    keys = list(itertools.product(UL, UL, TAU))
    big = max(keys, key=lambda k: abs(S[k]))
    k = T.get(big, 0.0) / S[big]
    return all(abs(T.get(x, 0.0) - k * S[x]) < TOL for x in keys), k


print("1. Piepho-Schatz (U' U' T2)_r against the SU(2) 3j in their bases")
S2, S3 = su2_tensor(4), su2_tensor(6)
p0, k0 = proportional(ps_tensor(PS3JM, 0), S2)
p1, k1 = proportional(ps_tensor(PS3JM, 1), S3)
print(f"  r = 0 is (3/2 3/2 2) on the T2 of j = 2: {p0} (factor {k0:+.6f});  "
      f"r = 1 is (3/2 3/2 3) on the T2 of j = 3: {p1} (factor {k1:+.6f})")
anti2 = all(abs(S2[(a, b, t)] + S2[(b, a, t)]) < TOL for a, b, t in itertools.product(UL, UL, TAU))
sym3 = all(abs(S3[(a, b, t)] - S3[(b, a, t)]) < TOL for a, b, t in itertools.product(UL, UL, TAU))
# the SU(2) 3j restricted to the 3 components of T2 in j has squared norm 3 / (2j + 1); Piepho-Schatz normalize
# the 3jm of O to 1, so the factor is sqrt((2j + 1) / 3)
check("  the transcription is the SU(2) 3j (r = 0: j = 2, antisymmetric; r = 1: j = 3, symmetric), factors "
      "sqrt(5/3), sqrt(7/3)",
      p0 and p1 and anti2 and sym3 and abs(abs(k0) - math.sqrt(5 / 3)) < 1e-8
      and abs(abs(k1) - math.sqrt(7 / 3)) < 1e-8)

# control: one entry with its sign changed
bad = [list(x) for x in PS3JM]
bad[2][3] = -bad[2][3]
pb, _ = proportional(ps_tensor([tuple(x) for x in bad], 0), S2)
check("  control (the sign of (nu lam 1)_0 changed) is detected", not pb)

# ---------------------------------------------------------------- 2. the cfp of (u')^3
# one-electron basis |3/2 m>, m doubled in (-3, -1, 1, 3); antisymmetric tensors as dicts over sorted tuples
M = [-3, -1, 1, 3]


def cg(j1, j2, J, m1, m2, MM):
    """<j1 m1 j2 m2 | J M> (doubled)."""
    return (-1) ** ((j1 - j2 + MM) // 2) * math.sqrt(J + 1) * threej(j1, j2, J, m1, m2, -MM)


def wedge(vecs):
    """The antisymmetric tensor u1 ^ ... ^ uk (vectors over M) as {sorted tuple: coefficient}."""
    out = {}
    for ms in itertools.product(M, repeat=len(vecs)):
        if len(set(ms)) < len(ms):
            continue
        c = math.prod(v.get(m, 0.0) for v, m in zip(vecs, ms))
        if c == 0:
            continue
        perm = sorted(range(len(ms)), key=lambda i: ms[i])
        sign = 1
        p = list(perm)
        for i in range(len(p)):
            while p[i] != i:
                j = p[i]
                p[i], p[j] = p[j], p[i]
                sign = -sign
        key = tuple(sorted(ms))
        out[key] = out.get(key, 0.0) + sign * c
    return out


def wedge_pair(pair, u):
    """(sum c (m1, m2)) ^ u, for a two-electron antisymmetric tensor given on sorted pairs."""
    out = {}
    for (m1, m2), c in pair.items():
        for k, v in wedge([{m1: 1.0}, {m2: 1.0}, u]).items():
            out[k] = out.get(k, 0.0) + c * v
    return out


def two(J, MM):
    """|J M> in wedge^2 of spin 3/2 (J = 0, 2 doubled: 0, 4), on sorted pairs, normalized."""
    out = {}
    for m1 in M:
        m2 = MM - m1
        if m2 in M and m1 < m2:
            out[(m1, m2)] = cg(3, 3, J, m1, m2, MM) - cg(3, 3, J, m2, m1, MM)
    n = math.sqrt(sum(c * c for c in out.values()))
    return {k: c / n for k, c in out.items()}


def combine(coeffs, J):
    out = {}
    for MM, c in coeffs.items():
        for k, v in two(J, MM).items():
            out[k] = out.get(k, 0.0) + c * v
    return out


# the parents in wedge^2 U' (Table C.6.1: E from j = 2: E theta = -|2 0>, E eps' = (-|2 -2> - |2 2>)/sqrt2)
parents = {
    'A1': [combine({0: 1.0}, 0)],
    'E': [combine({0: -1.0}, 4), combine({-4: -1 / r2, 4: -1 / r2}, 4)],
    'T2': [combine(T2[4][t], 4) for t in TAU],
}


def vnorm2(v):
    return sum(c * c for c in v.values())


def vdot(v, w):
    return sum(c * w.get(k, 0.0) for k, c in v.items())


# a state of (u')^3 = U': the three-electron states are the wedges of three of the four orbitals; take the
# normalized state psi = e1 ^ e2 ^ e3 (any one, the squares below do not depend on it)
psi = wedge([{-3: 1.0}, {-1: 1.0}, {1: 1.0}])
psi = {k: c / math.sqrt(vnorm2(psi)) for k, c in psi.items()}
# cfp^2 by parent X = sum over the parent states P and the added electron e of |<psi | A(P ^ e)>|^2, with the
# antisymmetrized product normalized as a state: A(P ^ e) = P ^ e (unit for orthonormal P, e not in P)
sq = {}
for X, Ps in parents.items():
    s = 0.0
    for P in Ps:
        for m in M:
            v = wedge_pair(P, {m: 1.0})
            s += vdot(psi, v) ** 2
    sq[X] = s
tot = sum(sq.values())
sqn = {X: v / tot for X, v in sq.items()}
print("2. the cfp^2 of (u')^3 by parent, normalized to sum 1: "
      + ", ".join(f"{X} {v:.6f}" for X, v in sqn.items()))
ps_vals = {'A1': 1 / r6, 'E': -1 / r3, 'T2': -1 / r2}
check("  equal to the squares of Piepho-Schatz (1/6, 1/3, 1/2) and proportional to dim(parent)",
      all(abs(sqn[X] - ps_vals[X] ** 2) < 1e-10 for X in sqn) and abs(sum(v ** 2 for v in ps_vals.values()) - 1) < TOL
      and all(abs(sqn[X] - d / 6) < 1e-10 for X, d in (('A1', 1), ('E', 2), ('T2', 3))))

# ---------------------------------------------------------------- 3. the parent-T2 cfp form is antisymmetric
# G(t, u, w) = vol(P_t ^ u ^ w): vol is the coefficient of (-3, -1, 1, 3) in the 4-fold wedge
def vol4(P, u, w):
    out = 0.0
    for (m1, m2), c in P.items():
        out += c * wedge([{m1: 1.0}, {m2: 1.0}, u, w]).get((-3, -1, 1, 3), 0.0)
    return out


G = {}
for ti, t in enumerate(TAU):
    for a in M:
        for b in M:
            G[(t, a, b)] = vol4(parents['T2'][ti], {a: 1.0}, {b: 1.0})
nonzero = any(abs(v) > 1e-8 for v in G.values())
antisym = all(abs(G[(t, a, b)] + G[(t, b, a)]) < TOL for t in TAU for a in M for b in M)
check("3. the parent-T2 cfp form G(t, u, w) is nonzero and antisymmetric in (u, w) (the r = 0 line)",
      nonzero and antisym)

# ---------------------------------------------------------------- 4. in the Lean separation of U T2 U
# check_ostar: the DHS lines of U T2 U are the T2 of j = 2 (antisymmetric) and j = 3 (symmetric) in U (x) U; C2
# holds the Lean lines (`DUt 2`, U from j = 5/2 and 3/2) in that basis, both orthonormal in the invariant metric.
types = [co.sym_type(F, 2) for _, F in co.dhs['t2']]
ia = types.index('antisymmetric')
comp = [co.C2[k][ia] for k in range(2)]  # the antisymmetric line in the Lean basis (orthogonal matrix)
sizes = sorted(abs(c) for c in comp)
print(f"4. the DHS lines of U T2 U: {types};  the antisymmetric line in the Lean basis: "
      f"({', '.join(f'{c.real:+.6f}' for c in comp)})")
check("  components of size 1/sqrt5, 2/sqrt5 (tan = 2): the parent-T2 cfp (square 1/2) splits as 1/10 + 2/5",
      abs(sizes[0] - 1 / r5) < 1e-8 and abs(sizes[1] - 2 / r5) < 1e-8
      and abs(0.5 * sizes[0] ** 2 - 0.1) < 1e-8 and abs(0.5 * sizes[1] ** 2 - 0.4) < 1e-8)

print("all checks passed" if ok_all else "SOME CHECKS FAILED")
sys.exit(0 if ok_all else 1)
