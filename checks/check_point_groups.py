# The non-abelian point groups and their double groups (LeanFS stage 174, K5), standard library only.
# Every point group G (32 crystallographic ones and the families C_nv, D_n, D_nh, D_nd for n <= 8, and T, T_d, T_h, O,
# O_h, I, I_h) is generated as a set of SU(2) matrices with a parity (the inversion does not act on the spin):
# its double group G* = {(U, pi)}. The map (U, pi) -> U is a homomorphism (the inversion is central).
#  * without the inversion it is injective: G* is isomorphic to the double group of the rotation group of its image,
#    which is checked to be D_m* (the binary dihedral group of order 4m), T*, O* or I* by the order, the class count
#    and the traces (`PullSys`: the 6-Gamma and 9-Gamma carry over along the isomorphism);
#  * with the inversion G* = G+* x C_i (`ParNine`, `Sys.par`, `MSys.par`).
# The core is then reported with what LeanFS has for it: D_n* with n even (`DicCh`, `DicCoup`, `msysD`), O* (`OStar`,
# channels and tables), I* (`IStar`, channels and tables); D_n* with n odd and T* have channels with D = C (pending).
# Usage: python3 check_point_groups.py
import cmath
import math
from collections import Counter

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


def su2(axis, angle):
    x, y, z = axis
    nrm = math.sqrt(x * x + y * y + z * z)
    x, y, z = x / nrm, y / nrm, z / nrm
    c, s = math.cos(angle / 2), math.sin(angle / 2)
    return ((complex(c, -s * z), complex(-s * y, -s * x)), (complex(s * y, -s * x), complex(c, s * z)))


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def key(g):
    U, p = g
    return (tuple(round(v.real, 7) + 0.0 for r in U for v in r) + tuple(round(v.imag, 7) + 0.0 for r in U for v in r), p)


def gmul(g, h):
    return (mul(g[0], h[0]), g[1] ^ h[1])


def closure(gens):
    one = (((1 + 0j, 0j), (0j, 1 + 0j)), 0)
    els = {key(one): one}
    frontier = [one]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                x = gmul(g, h)
                k = key(x)
                if k not in els:
                    els[k] = x
                    new.append(x)
        frontier = new
        if len(els) > 1000:
            raise RuntimeError("too large")
    return list(els.values())


def inverse(g):
    U, p = g
    return (((U[1][1], -U[0][1]), (-U[1][0], U[0][0])), p)


def classes(G):
    seen, n = set(), 0
    for g in G:
        k = key(g)
        if k in seen:
            continue
        n += 1
        for h in G:
            seen.add(key(gmul(gmul(h, g), inverse(h))))
    return n


def signature(G):
    """Class count and the multiset of rounded traces of the SU(2) parts."""
    return classes(G), sorted(Counter(round((g[0][0][0] + g[0][1][1]).real, 6) + 0.0 for g in G).items())


# ---------------------------------------------------------------- the reference cores (rotation double groups)
def rot(axis, k):           # rotation by 2 pi / k, parity 0
    return (su2(axis, 2 * math.pi / k), 0)


def inv_(g):                # times the inversion
    return (g[0], 1 - g[1])


Z = (0, 0, 1)
X = (1, 0, 0)


def Dstar(m):
    return closure([rot(Z, m), rot(X, 2)])


def Tstar():
    return closure([rot((1, 1, 1), 3), rot(Z, 2)])


def Ostar():
    return closure([rot((1, 1, 1), 3), rot(Z, 4)])


def Istar():
    phi = (1 + 5 ** 0.5) / 2
    return closure([rot((0, 1, phi), 5), rot((1, 1, 1), 3)])


CORES = {}
for m in range(2, 17):
    CORES[f"D{m}*"] = signature(Dstar(m))
CORES["T*"], CORES["O*"], CORES["I*"] = signature(Tstar()), signature(Ostar()), signature(Istar())
ORDERS = {**{f"D{m}*": 4 * m for m in range(2, 17)}, "T*": 24, "O*": 48, "I*": 120}


def lean_status(core):
    if core.startswith("D"):
        m = int(core[1:-1])
        return "msysD (DicCoup)" if m % 2 == 0 else "pending (D = C channel)"
    return {"T*": "pending (D = C channels)", "O*": "OStar (channels, tables)", "I*": "IStar (channels, tables)"}[core]


# ---------------------------------------------------------------- the point groups
def sigma(axis_normal):     # a mirror: the inversion times the rotation by pi about the normal
    return inv_(rot(axis_normal, 2))


def S(k):                   # improper rotation S_k = sigma_h C_k
    return gmul(sigma(Z), rot(Z, k))


GROUPS = []
for n in range(2, 9):
    GROUPS.append((f"D{n}", [rot(Z, n), rot(X, 2)], 2 * n))
    GROUPS.append((f"C{n}v", [rot(Z, n), sigma((0, 1, 0))], 2 * n))
    GROUPS.append((f"D{n}h", [rot(Z, n), rot(X, 2), sigma(Z)], 4 * n))
    GROUPS.append((f"D{n}d", [S(2 * n), rot(X, 2)], 4 * n))
GROUPS += [("T", [rot((1, 1, 1), 3), rot(Z, 2)], 12), ("Td", [rot((1, 1, 1), 3), S(4)], 24),
           ("Th", [rot((1, 1, 1), 3), rot(Z, 2), inv_(rot(Z, 1))], 24), ("O", [rot((1, 1, 1), 3), rot(Z, 4)], 24),
           ("Oh", [rot((1, 1, 1), 3), rot(Z, 4), inv_(rot(Z, 1))], 48)]
phi = (1 + 5 ** 0.5) / 2
GROUPS += [("I", [rot((0, 1, phi), 5), rot((1, 1, 1), 3)], 60),
           ("Ih", [rot((0, 1, phi), 5), rot((1, 1, 1), 3), inv_(rot(Z, 1))], 120)]
CRYST = {"D2", "D3", "D4", "D6", "C2v", "C3v", "C4v", "C6v", "D2h", "D3h", "D4h", "D6h", "D2d", "D3d", "T", "Td",
         "Th", "O", "Oh"}

bad = 0
rows = []
for name, gens, order in GROUPS:
    G = closure(gens)
    ok_order = len(G) == 2 * order
    has_I = any(g[1] == 1 and abs(g[0][0][0] - 1) < 1e-9 and abs(g[0][1][1] - 1) < 1e-9 for g in G)
    proper = closure([(g[0], 0) for g in gens])        # the image of (U, pi) -> U
    if has_I:
        rel = "x C_i"
        ok_size = len(proper) * 2 == len(G)
        base = proper
    else:
        rel = "iso"
        ok_size = len(proper) == len(G)
        base = proper
    sig = signature(base)
    cores = [c for c, s in CORES.items() if s == sig and ORDERS[c] == len(base)]
    ok = ok_order and ok_size and len(cores) == 1
    if not ok:
        bad += 1
    core = cores[0] if cores else "?"
    abelian = all(key(gmul(a, b)) == key(gmul(b, a)) for a in G for b in G)
    rows.append((name, len(G), rel, core, lean_status(core) if cores else "?", abelian, name in CRYST))
print(f"{'group':6} {'|G*|':>5}  {'relation':8} {'core':5}  LeanFS")
for name, o, rel, core, st, ab, cr in rows:
    print(f"{name:6} {o:5}  {rel:8} {core:5}  {st}{'  (crystallographic)' if cr else ''}{'  abelian!' if ab else ''}")
report("every group: |G*| = 2|G|, the core identified uniquely (order, classes, traces), the relation iso or x C_i",
       bad == 0, f"{len(GROUPS)} groups, bad {bad}")
report("all 19 non-abelian crystallographic point groups are in the list", CRYST <= {r[0] for r in rows})
report("no double group in the list is abelian", not any(r[5] for r in rows))
# the classical isomorphisms
iso = {r[0]: r[3] for r in rows}
claims = [(f"C{n}v", f"D{n}*") for n in range(2, 9)] + [(f"D{n}d", f"D{2 * n}*") for n in range(2, 9, 2)] + \
         [(f"D{n}h", f"D{2 * n}*") for n in range(3, 9, 2)] + [("Td", "O*")] + \
         [(f"D{n}h", f"D{n}*") for n in range(2, 9, 2)] + [(f"D{n}d", f"D{n}*") for n in range(3, 9, 2)] + \
         [("Th", "T*"), ("Oh", "O*"), ("Ih", "I*")]
okc = all(iso[g] == c for g, c in claims)
report("C_nv = D_n*, D_nd = D_2n* (n even), D_nh = D_2n* (n odd), T_d = O*; x C_i: D_nh (n even), D_nd (n odd), "
       "T_h, O_h, I_h", okc, f"{len(claims)} claims")
# control: a wrong core is rejected
report("control: D4* and O* are told apart", CORES["D4*"] != CORES["O*"] or ORDERS["D4*"] != ORDERS["O*"])
cover = Counter(r[4] for r in rows)
print("  LeanFS status of the cores:", dict(cover))
print("FAIL" if FAIL else "all checks passed")
assert not FAIL
