"""The couplings, 6-Gamma and 9-Gamma of the linear groups C_inf_v and D_inf_h for every Lambda, in closed form and
in the convention of tables/lf/Cinfv.json (real basis). Standard library only.

Irreps. Sigma+, Sigma- (dimension 1) and Lambda = 1, 2, 3, ... (dimension 2), named as in the table
`Pi Delta Phi Gamma H I K L` for Lambda = 1..8 and `E9`, `E10`, ... beyond. The basis of Lambda is (c, s), the
functions cos(Lambda phi), sin(Lambda phi): a rotation by alpha acts as [[cos La, -sin La], [sin La, cos La]], the
reflection sigma_v(xz) as diag(1, -1); Sigma- is -1 under the reflections. For D_inf_h every label carries g or u
(`Sigmag+`, `Piu`, `E9g`, ...), and the couplings are those of C_inf_v with the parities multiplied.

Couplings x (x) y -> z, B[(i, j), k] = the coefficient of e_i (x) e_j in the vector k of z (rows i * dim y + j), with
a, b > 0 the Lambda of x, y and r = 1/sqrt 2:
  Sigma+ (x) y -> y, x (x) Sigma+ -> x :   the identity
  Sigma- (x) Sigma- -> Sigma+ :            1
  Sigma- (x) b -> b,  a (x) Sigma- -> a :  c = sigma s,  s = -sigma c
  a (x) b -> a + b :                       c = r (c c - s s),   s = r (c s + s c)
  a (x) b -> |a - b|, a > b :              c = r (c c + s s),   s = r (s c - c s)
  a (x) b -> |a - b|, a < b :              c = r (c c + s s),   s = r (c s - s c)
  a (x) a -> Sigma+ :                      r (c c + s s)
  a (x) a -> Sigma- :                      r (c s - s c)
(these are the products of the functions: cos a cos b = (cos(a+b) + cos(a-b))/2 and so on). The 6-Gamma and the
9-Gamma follow by the finite contractions of tools/lfshell.py (`six_entry`, `nine_entry`), with this object as the
`table`; no Lambda is cut off. LeanFS: `LinCoupling` (the intertwiners in weights), `LinSix`, `TabLin` (the table
against the weights, `cplOK`), `ParNine` (parity).
checks/check_linear_closed.py: equal to every coupling and 6-Gamma of Cinfv.json; intertwining for the continuous
group; unitarity and the pentagon beyond the table.
"""
import math

NAMES = ["Pi", "Delta", "Phi", "Gamma", "H", "I", "K", "L"]
R2 = 1 / math.sqrt(2)


class Linear:
    """C_inf_v (inversion = False) or D_inf_h (inversion = True) as a `table` for tools/lfshell.py."""

    def __init__(self, inversion=False):
        self.inversion = inversion
        self.unit = "Sigmag+" if inversion else "Sigma+"
        self._c = {}

    # ---- labels: (kind, Lambda, parity) with kind '+', '-' (Sigma) or 'E'
    def parse(self, x):
        par = None
        if x.startswith("Sigma"):
            body = x[5:]
            if self.inversion:
                par, body = body[0], body[1:]
            return (body, 0, par)
        if self.inversion:
            x, par = x[:-1], x[-1]
        lam = NAMES.index(x) + 1 if x in NAMES else int(x[1:])
        return ("E", lam, par)

    def name(self, kind, lam, par=None):
        p = par if self.inversion else ""
        if kind in "+-":
            return f"Sigma{p}{kind}"
        return (NAMES[lam - 1] if lam <= len(NAMES) else f"E{lam}") + p

    def lam(self, x):
        return self.parse(x)[1]

    def dim(self, x):
        return 1 if self.parse(x)[0] in "+-" else 2

    def products(self, x, y):
        (kx, a, px), (ky, b, py) = self.parse(x), self.parse(y)
        par = None if not self.inversion else ("g" if px == py else "u")
        if kx != "E" and ky != "E":
            return [self.name("+" if kx == ky else "-", 0, par)]
        if kx != "E" or ky != "E":
            return [self.name("E", a + b, par)]
        out = []
        if a == b:
            out += [self.name("+", 0, par), self.name("-", 0, par)]
        else:
            out.append(self.name("E", abs(a - b), par))
        out.append(self.name("E", a + b, par))
        return out

    def cgs(self, x, y, z):
        key = (x, y, z)
        if key not in self._c:
            self._c[key] = [self._cg(x, y, z)] if z in self.products(x, y) else []
        return self._c[key]

    def _cg(self, x, y, z):
        (kx, a, _), (ky, b, _), (kz, c, _) = self.parse(x), self.parse(y), self.parse(z)
        if kx == "+":
            return [[1.0]] if ky != "E" else [[1.0, 0.0], [0.0, 1.0]]
        if ky == "+":
            return [[1.0]] if kx != "E" else [[1.0, 0.0], [0.0, 1.0]]
        if kx == "-" and ky == "-":
            return [[1.0]]
        if kx == "-" or ky == "-":                 # rows (sigma, c), (sigma, s) or (c, sigma), (s, sigma)
            return [[0.0, -1.0], [1.0, 0.0]]
        # rows cc, cs, sc, ss
        if kz == "+":
            return [[R2], [0.0], [0.0], [R2]]
        if kz == "-":
            return [[0.0], [R2], [-R2], [0.0]]
        if c == a + b:
            return [[R2, 0.0], [0.0, R2], [0.0, R2], [-R2, 0.0]]
        if a > b:
            return [[R2, 0.0], [0.0, -R2], [0.0, R2], [R2, 0.0]]
        return [[R2, 0.0], [0.0, R2], [0.0, -R2], [R2, 0.0]]

    def rep(self, x, alpha, reflect):
        """The matrix of the rotation by alpha (then the reflection sigma_v(xz) if reflect) on the irrep x."""
        k, a, _ = self.parse(x)
        if k == "+":
            return [[1.0]]
        if k == "-":
            return [[-1.0 if reflect else 1.0]]
        c, s = math.cos(a * alpha), math.sin(a * alpha)
        M = [[c, -s], [s, c]]
        if reflect:
            M = [M[0], [-M[1][0], -M[1][1]]]
        return M
