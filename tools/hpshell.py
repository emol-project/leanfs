"""The exact strings of the shell tables whose squares may be irrational, from a computation with about 70 digits.
Standard library only.

`lftab.ssq` guesses a fraction from a float. That is safe only where every square R^2 is rational. In the shells
G^n and H^n of I many squares are (a + b sqrt5)/c, and up to v1.12.0 130 of them were stored as wrong fractions with
large denominators. No tolerance repairs this: a wrong fraction came as close as 2.7e-13 to the float, and right ones
are off by up to 4e-13. Here the generators gen_shells.py and gen_optensor.py run again, unchanged, on fixed-point
numbers (integers over 2^240):
  * the irreps of the group table are recognized in Q(sqrt2, sqrt3, sqrt5) (gen_lean_tabq.rec), evaluated to all
    digits, and are homomorphisms to 1e-60;
  * its couplings are made again by the rule of gen_groups.copies and agree with the table to 1e-12;
  * a string "p/q" is written only if |R^2 - p/q| < 1e-50 with q <= 10^12, else null. (An irrational number meets such
    a fraction by chance with a probability of about 1e-26.)
This is a numerical check with many digits, not a proof.

  rows(kind, group, gamma)   the rows of the table, kind "cfp" or "optensor": value (float) and value_ssq
  fill(t)                    put these strings into the table t made with floats; the decimals stay as they are
"""
import importlib.util
import math
import os
import types
from fractions import Fraction as Fr

import gen_lean_tabq as G
import lftab as L

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
P = 240
ONE_M = 1 << P
EPS = Fr(1, 10 ** 50)
_float_m = {}


def _m(x):
    """The numerator over 2^P. A float must be a short dyadic number (0.0, 1.0, 0.5): a rounded one is an error."""
    if isinstance(x, HP):
        return x.m
    if isinstance(x, int):
        return x << P
    if isinstance(x, float):
        x = Fr(x)
        if x.denominator > 1024:
            raise TypeError("a rounded float in the high-precision computation")
    if isinstance(x, Fr):
        return (x.numerator << P) // x.denominator
    raise TypeError(type(x))


class HP:
    """A real number m / 2^P."""
    __slots__ = ("m",)

    def __init__(self, m):
        self.m = m

    def __add__(self, o):
        return HP(self.m + _m(o))
    __radd__ = __add__

    def __sub__(self, o):
        return HP(self.m - _m(o))

    def __rsub__(self, o):
        return HP(_m(o) - self.m)

    def __mul__(self, o):
        return HP(self.m * o if isinstance(o, int) else (self.m * _m(o)) >> P)
    __rmul__ = __mul__

    def __truediv__(self, o):
        return HP(self.m // o if isinstance(o, int) else (self.m << P) // _m(o))

    def __rtruediv__(self, o):
        return HP((_m(o) << P) // self.m)

    def __neg__(self):
        return HP(-self.m)

    def __abs__(self):
        return HP(abs(self.m))

    def _cmp(self, o):
        if isinstance(o, float):          # thresholds: any float, taken exactly
            if o not in _float_m:
                _float_m[o] = int(Fr(o) * ONE_M)
            return self.m - _float_m[o]
        return self.m - _m(o)

    def __lt__(self, o):
        return self._cmp(o) < 0

    def __le__(self, o):
        return self._cmp(o) <= 0

    def __gt__(self, o):
        return self._cmp(o) > 0

    def __ge__(self, o):
        return self._cmp(o) >= 0

    def __eq__(self, o):
        return self._cmp(o) == 0

    def __hash__(self):
        return hash(self.m)

    def __bool__(self):
        return self.m != 0

    def __float__(self):
        return self.m / ONE_M

    def __round__(self, n=None):
        return round(float(self), n)


ZERO = HP(0)


def sqrt(x):
    """The root of an HP number, an integer (also as a float) or a fraction."""
    if isinstance(x, float):
        if not x.is_integer():
            raise TypeError("the root of a rounded float in the high-precision computation")
        x = int(x)
    return HP(math.isqrt(_m(x) << P))


def ssq(R):
    """The signed square "p/q" of R if R^2 = p/q to 1e-50, else None."""
    x = Fr(R.m * R.m, 1 << 2 * P)
    f = x.limit_denominator(10 ** 12)
    if abs(x - f) > EPS:
        return None
    return ("-" if R.m < 0 else "") + str(f)


# ---------------------------------------------------------------- the group table
def of_field(x):
    """The float x, recognized in Q(sqrt2, sqrt3, sqrt5), with all digits."""
    q = G.rec(x)
    out = ZERO
    for k, c in q.v.items():
        assert k < G.IB, "a complex number"
        out = out + sqrt(math.prod(p for b, p in enumerate((2, 3, 5)) if k >> b & 1)) * c
    return out


def dot(a, b):
    return sum((x * y for x, y in zip(a, b) if x.m and y.m), ZERO)


def group(name):
    """The table of a group with real irreps, in HP."""
    G.set_field("Q")
    t = L.load(os.path.join(ROOT, "tables", "lf", f"{name}.json"))
    irr = t["_irrep"]
    n = t["group"]["order"]
    for r in t["irreps"]:
        assert r["real"], "real irreps only"
        M = r["matrices"] = [[[of_field(v) for v in row] for row in m] for m in r["matrices"]]
        cols = [list(zip(*m)) for m in M]
        for g in range(n):
            for h in range(n):
                for row, want in zip(M[g], M[t["_mul"][g][h]]):
                    assert all(abs(dot(row, c) - w) < 1e-60 for c, w in zip(cols[h], want)), "homomorphism"
    for c in t["couplings"]:
        x, y, z = irr[c["x"]], irr[c["y"]], irr[c["z"]]
        dx, dy, dz = x["dim"], y["dim"], z["dim"]
        Ds = [[[a * b for a in ra for b in rb] for ra in A for rb in B] for A, B in zip(x["matrices"], y["matrices"])]

        def cand(i, j, s):
            v = [ZERO] * (dx * dy)
            if s == 0 or i == j:
                v[i * dy + j] = HP(ONE_M)
            else:
                v[i * dy + j], v[j * dy + i] = 1 / sqrt(2), s / sqrt(2)
            return v

        def proj(k, w):
            acc = [ZERO] * len(w)
            for g in range(n):
                e = z["matrices"][g][k][0]
                if e.m:
                    acc = [a + e * dot(row, w) for a, row in zip(acc, Ds[g])]
            return [dz * a / n for a in acc]
        if x is y:
            cands = [cand(i, j, 1) for i in range(dx) for j in range(i, dx)]
            cands += [cand(i, j, -1) for i in range(dx) for j in range(i + 1, dx)]
        else:
            cands = [cand(i, j, 0) for i in range(dx) for j in range(dy)]
        firsts, Bs = [], []
        for v in cands:
            if len(Bs) == c["mult"]:
                break
            w = proj(0, v)
            for u in firsts:
                f = dot(u, w)
                w = [b - f * a for a, b in zip(u, w)]
            nw = sqrt(dot(w, w))
            if nw > 1e-7:
                w = [a / nw for a in w]
                firsts.append(w)
                Bs.append([list(r) for r in zip(*(proj(k, w) for k in range(dz)))])
        assert len(Bs) == c["mult"]
        for B, Bf in zip(Bs, c["cg"]):
            assert all(abs(float(a) - b) < 1e-12 for r, rf in zip(B, Bf) for a, b in zip(r, rf)), "coupling"
        t["_cg"][(c["x"], c["y"], c["z"])] = Bs
    return t


# ---------------------------------------------------------------- the generators on HP numbers
def _root(q):
    """The root of a fraction as HP with its sign kept apart: q = (sign, square)."""
    return q[0] * sqrt(q[1])


def spin_cg_top(S2, S02):
    return (HP(ONE_M), 0) if S02 == S2 - 1 else (sqrt(Fr(S2 + 1, S2 + 2)), 1)


def cg_half(sigma, tau, k, mu):
    return cg_spin(0.5, 0.5 - sigma, 0.5, 0.5 - tau, k, mu)


def cg_spin(j1, m1, j2, m2, j, m):
    """gen_optensor.cg_spin with an exact square."""
    j1, m1, j2, m2, j, m = map(Fr, (j1, m1, j2, m2, j, m))
    if m1 + m2 != m or abs(m) > j or j < abs(j1 - j2) or j > j1 + j2:
        return 0

    def f(x):
        assert x.denominator == 1
        return math.factorial(int(x))
    sq = (2 * j + 1) * Fr(f(j1 + j2 - j) * f(j1 - j2 + j) * f(j2 - j1 + j), f(j1 + j2 + j + 1))
    sq *= f(j1 + m1) * f(j1 - m1) * f(j2 + m2) * f(j2 - m2) * f(j + m) * f(j - m)
    s = Fr(0)
    for z in range(int(j1 + j2 + j) + 2):
        ds = [Fr(z), j1 + j2 - j - z, j1 - m1 - z, j2 + m2 - z, j - j2 + m1 + z, j - j1 - m2 + z]
        if min(ds) >= 0:
            s += Fr((-1) ** z, math.prod(f(x) for x in ds))
    return _root((1 if s > 0 else -1, sq * s * s)) if s else 0


def _copy(name, **names):
    """A private copy of a generator with some of its names replaced."""
    spec = importlib.util.spec_from_file_location("hp_" + name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    vars(mod).update(names)
    return mod


def _namespace(mod, **names):
    return types.SimpleNamespace(**{k: v for k, v in vars(mod).items() if not k.startswith("__")} | names)


_groups = {}


def rows(kind, grp, gamma):
    if grp not in _groups:
        _groups[grp] = group(grp)
    tab = _groups[grp]
    common = dict(L=_namespace(L, load=lambda path: tab, ssq=ssq), math=_namespace(math, sqrt=sqrt), re_=lambda x: x)
    gs = _copy("gen_shells", HP_SHELLS=(), ONE=HP(ONE_M), spin_cg_top=spin_cg_top, **common)
    if kind == "cfp":
        t = gs.build(grp, gamma)
    else:
        t = _copy("gen_optensor", GS=gs, cg_half=cg_half, cg_spin=cg_spin, **common).build(grp, gamma)
    assert t["checks"]["reconstruction_max_error"] < 1e-60
    return t["cfp" if kind == "cfp" else "operators"]


NUMBERS = ("value", "value_ssq")


def same_row(a, b):
    """The same labels, and decimals equal to 1e-12."""
    return ({k: v for k, v in a.items() if k not in NUMBERS} == {k: v for k, v in b.items() if k not in NUMBERS}
            and abs(a["value"] - b["value"]) < 1e-12)


def fill(t):
    old = t["cfp" if t["kind"] == "cfp" else "operators"]
    new = rows(t["kind"], t["shell"]["group"], t["shell"]["orbital"])
    assert len(old) == len(new) and all(map(same_row, old, new)), "the float and the high-precision table differ"
    for a, b in zip(old, new):
        a["value_ssq"] = b["value_ssq"]
    return t
