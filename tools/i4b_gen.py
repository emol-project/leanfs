"""I4b generator: writes the product part of LeanFS/IStarMult.lean (maps, values, functionals, Decomps).
Usage: python tools/i4b_gen.py tools/i4b_tmpl.lean <output>."""
import sys
from fractions import Fraction as F
from itertools import combinations
from math import lcm



def mono(n, k):
    return {(n - k, k): F(1)}


def add(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}


def lin(*terms):
    r = {}
    for c, p in terms:
        r = add(r, p, c)
    return r


def trv(r, f, v):
    P = {}
    for (a, b), c in v.items():
        for (e, g), h in f.items():
            k = (a, b, e, g)
            P[k] = P.get(k, 0) + c * h
    for _ in range(r):
        Q = {}
        for (a, b, e, g), c in P.items():
            if a and g:
                k = (a - 1, b, e, g - 1)
                Q[k] = Q.get(k, 0) + c * a * g
            if b and e:
                k = (a, b - 1, e - 1, g)
                Q[k] = Q.get(k, 0) - c * b * e
        P = {k: v for k, v in Q.items() if v}
    out = {}
    for (a, b, e, g), c in P.items():
        out[(a + e, b + g)] = out.get((a + e, b + g), 0) + c
    return {k: v for k, v in out.items() if v}


def ev(p, pt):
    x, y = pt
    return sum(c * F(x) ** a * F(y) ** b for (a, b), c in p.items())


f12 = {(11, 1): F(1), (6, 6): F(11), (1, 11): F(-1)}
E = {
    'G': [mono(6, 2), mono(6, 4), lin((2, mono(6, 1)), (1, mono(6, 6))), lin((1, mono(6, 0)), (-2, mono(6, 5)))],
    'T2': [mono(6, 3), lin((3, mono(6, 1)), (-1, mono(6, 6))), lin((1, mono(6, 0)), (3, mono(6, 5)))],
    'E2': [lin((1, mono(7, 0)), (-7, mono(7, 5))), lin((7, mono(7, 2)), (1, mono(7, 7)))],
}
ES = {
    'G': ["X 0 ^ 4 * X 1 ^ 2", "X 0 ^ 2 * X 1 ^ 4", "(2 : ℂ) • (X 0 ^ 5 * X 1 ^ 1) + X 0 ^ 0 * X 1 ^ 6",
          "X 0 ^ 6 * X 1 ^ 0 + (-2 : ℂ) • (X 0 ^ 1 * X 1 ^ 5)"],
    'T2': ["X 0 ^ 3 * X 1 ^ 3", "(3 : ℂ) • (X 0 ^ 5 * X 1 ^ 1) + (-1 : ℂ) • (X 0 ^ 0 * X 1 ^ 6)",
           "X 0 ^ 6 * X 1 ^ 0 + (3 : ℂ) • (X 0 ^ 1 * X 1 ^ 5)"],
    'E2': ["X 0 ^ 7 * X 1 ^ 0 + (-7 : ℂ) • (X 0 ^ 2 * X 1 ^ 5)", "(7 : ℂ) • (X 0 ^ 5 * X 1 ^ 2) + X 0 ^ 0 * X 1 ^ 7"],
}
DEG = {'G': 6, 'T2': 6, 'E2': 7}
SIMPLE = {'G': [0, 1, 2, 3], 'T2': [0, 1, 2], 'E2': [0, 1]}
LEAN = {'G': ('pG', 'cG', 'inv_G', 'finrank_G', 'tvG'), 'T2': ('pT2', 'cT2', 'inv_T2', 'finrank_T2', 'tvT'),
        'E2': ('pE2', 'cE2', 'inv_E2', 'finrank_E2', 'tvE')}
CH = ['a', 'e1', 't1', "g'", 'h', "i'", 't2', 'g', 'e2']
SPIN = {'a': 0, 'e1': 1, 't1': 2, "g'": 3, 'h': 4, "i'": 5}


def frs(c):
    c = F(c)
    s = f"{c.numerator}" if c.denominator == 1 else f"{c.numerator} / {c.denominator}"
    return f"({s})" if c < 0 else s


# ---------- functionals ----------
PTS = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (1, -2), (1, 3), (1, -3), (1, 4)]


def nullspace(rows, ncol):
    """basis of {c : rows . c = 0}."""
    M = [list(r) for r in rows]
    piv = []
    rk = 0
    for col in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        t = M[rk][col]
        M[rk] = [a / t for a in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col]:
                s = M[i][col]
                M[i] = [a - s * b for a, b in zip(M[i], M[rk])]
        piv.append(col)
        rk += 1
    free = [c for c in range(ncol) if c not in piv]
    out = []
    for f in free:
        v = [F(0)] * ncol
        v[f] = F(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][f]
        out.append(v)
    return out


def find_phi(compl, targets):
    """points and integer coefficients c with sum c_p ev_p(v) = 0 on compl, nonzero on every target list entry."""
    for s in range(1, len(PTS) + 1):
        for S in combinations(PTS, s):
            rows = [[ev(v, p) for p in S] for v in compl]
            for c in nullspace(rows, s):
                if all(c) and all(any(sum(ci * ev(t, p) for ci, p in zip(c, S)) for t in ts) for ts in targets):
                    m = lcm(*[x.denominator for x in c])
                    return S, [x * m for x in c]
    raise ValueError


def pt_lean(p):
    return f"![{p[0]}, {p[1]}]" if p[1] >= 0 else f"![{p[0]}, -{-p[1]}]"


# ---------- products ----------
prods = [
    ('GG', 3, 'G', [("g'", [3]), ("i'", [2]), ("i'", [1, 7])]),
    ('IT', 5, 'T2', [('e1', [5]), ("g'", [4]), ("i'", [3]), ("i'", [2, 7])]),
    ('IG', 5, 'G', [('e1', [5]), ("g'", [4]), ("g'", [1, 9]), ("i'", [3]), ("i'", [2, 7]), ('e2', [2])]),
    ('GT', 3, 'T2', [("g'", [3]), ("i'", [2]), ('e2', [1])]),
    ('GE', 3, 'E2', [('h', [3]), ('t2', [2])]),
    ('IE', 5, 'E2', [('t1', [5]), ('h', [4]), ('g', [3])]),
]
TITLE = {'GG': "`G′ ⊗ G = G′ + 2I′`", 'IT': "`I′ ⊗ T₂ = E₁′ + G′ + 2I′`",
         'IG': "`I′ ⊗ G = E₁′ + 2G′ + 2I′ + E₂′`", 'GT': "`G′ ⊗ T₂ = G′ + I′ + E₂′`",
         'GE': "`G′ ⊗ E₂′ = H + T₂`", 'IE': "`I′ ⊗ E₂′ = T₁ + H + G`"}


def image(n, X, st, k, j):
    p = trv(st[0], E[X][j], mono(n, k))
    for r in st[1:]:
        p = trv(r, f12, p)
    return p


def outdeg(n, X, st):
    d = n + DEG[X] - 2 * st[0]
    for r in st[1:]:
        d += 12 - 2 * r
    return d


def tvlist(n, X):
    return [(k, j) for j in SIMPLE[X] for k in range(n + 1)]


def poly_str(n, X, st, k, j):
    s = f"trv {st[0]} ({ES[X][j]}) (X 0 ^ {n - k} * X 1 ^ {k})"
    for r in st[1:]:
        s = f"trv {r} f12 ({s})"
    return s


# projection targets: channel -> (V N, functional name, complement)
bI7 = [trv(5, f12, mono(5, k)) for k in range(6)]
proj = {'e2': (7, 'φ7', 'D7', 1), 't2': (6, 'φT', 'D6', 0), 'g': (6, 'φG', 'D6', 1)}
compl = {'φ7': bI7, 'φT': E['G'], 'φG': E['T2']}
tgts = {'φ7': [], 'φT': [], 'φG': []}
for key, n, X, maps in prods:
    for ch, st in maps:
        if ch in proj:
            tgts[proj[ch][1]].append([image(n, X, st, k, j) for k, j in tvlist(n, X)])
phis = {name: find_phi(compl[name], tgts[name]) for name in compl}


def phival(name, p):
    S, c = phis[name]
    return sum(ci * ev(p, q) for ci, q in zip(c, S))




def wrap(s, ind="  ", cont="    ", width=120):
    words = s.split(" ")
    out, cur = [], ind + words[0]
    for w in words[1:]:
        if len(cur) + 1 + len(w) > width:
            out.append(cur)
            cur = cont + w
        else:
            cur += " " + w
    out.append(cur)
    return out


L = []


def A(s=""):
    L.append(s)


def AW(s, ind="  ", cont="    "):
    L.extend(wrap(s, ind, cont))


def AT(s, tac):
    """a rewrite and a closing tactic: one line if it fits, else the tactic on its own line."""
    if len("  " + s + "; " + tac) <= 120:
        A("  " + s + "; " + tac)
    else:
        AW(s)
        A("  " + tac)


# functional definitions
for name, (S, c) in phis.items():
    N = 7 if name == 'φ7' else 6
    what = {'φ7': "the image of `bI₇`", 'φT': "`G`", 'φG': "`T₂`"}[name]
    A(f"/-- A functional on `V {N}` vanishing on {what}. -/")
    A(f"noncomputable def {name} : V {N} →ₗ[ℂ] ℂ :=")
    AW(" + ".join(f"({frs(ci)} : ℂ) • evAt {N} {pt_lean(q)}" for ci, q in zip(c, S)))
    A(f"lemma {name}_apply (v : V {N}) :")
    AW(f"{name} v = " + " + ".join(f"{frs(ci)} * eval {pt_lean(q)} v.1" for ci, q in zip(c, S)) + " := by",
       "    ", "      ")
    A(f"  simp only [{name}, LinearMap.add_apply, LinearMap.smul_apply, evAt_apply, smul_eq_mul]")
    A()
# vanishing on the complement
for name in ['φT', 'φG']:
    X = 'G' if name == 'φT' else 'T2'
    e = 'eG' if X == 'G' else 'eT2'
    for j in range(len(E[X])):
        assert phival(name, E[X][j]) == 0
        A(f"lemma {name}_{j} : {name} ({e} {j}) = 0 := by")
        AT(f"rw [{name}_apply, show ({e} {j}).1 = {ES[X][j]} from rfl]", "norm_num [smul_eq_C_mul]")
    sp = 'pG' if X == 'G' else 'pT2'
    A(f"lemma {name}_span (v : {sp}) : {name} v.1 = 0 :=")
    A(f"  vanish_span {name} {e} (fun i => by fin_cases i; exacts [" +
      ", ".join(f"{name}_{j}" for j in range(len(E[X]))) + "]) v.2")
    A()
for k in range(6):
    assert phival('φ7', bI7[k]) == 0
    A(f"lemma φ7_bI_{k} : φ7 (bI₇ (mono 5 {k})) = 0 := by")
    AT(f"rw [φ7_apply, show (bI₇ (mono 5 {k})).1 = trv 5 f12 (X 0 ^ {5 - k} * X 1 ^ {k}) from rfl]", "trv_num")
A("lemma φ7_bI (v : V 5) : φ7 (bI₇ v) = 0 :=")
A("  vanish_span (φ7 ∘ₗ bI₇) (mono 5) (fun i => by")
A("    fin_cases i; exacts [φ7_bI_0, φ7_bI_1, φ7_bI_2, φ7_bI_3, φ7_bI_4, φ7_bI_5]) (mono_span 5 v)")
A()

nval = 0
phi_end = len(L)
HPHI = {'φ7': 'hφ7', 'φT': 'hφT', 'φG': 'hφG'}
for key, n, X, maps in prods:
    sp, cX, invX, frX, tv = LEAN[X]
    m = {}
    for ch, st in maps:
        m.setdefault(ch, []).append(st)
    zero = [ch for ch in CH if ch not in m]
    W = f"V {n} ⊗[ℂ] {sp}"
    A(f"/-! ### {TITLE[key]} -/")
    A()
    A(f"/-- The multiplicities of the channels in {TITLE[key].split(' =')[0]}`. -/")
    A(f"def m{key} : Ch → ℕ")
    for ch in CH:
        if ch in m:
            A(f"  | .{ch} => {len(m[ch])}")
    A("  | _ => 0")
    A()

    def inner(st):
        N0 = n + DEG[X] - 2 * st[0]
        s = f"trvB {st[0]} {n} {DEG[X]} {N0} rfl ∘ₗ inS {n} {sp}"
        c = f"(comm_trvB {st[0]} {n} {DEG[X]} {N0} rfl).comp (comm_inS {n} {sp} {invX})"
        d = N0
        for r in st[1:]:
            d2 = d + 12 - 2 * r
            s = f"trvV {r} f12_hom {d} {d2} rfl ∘ₗ {s}"
            c = f"(comm_f12 {r} {d} {d2} rfl).comp ({c})"
            d = d2
        return s, c, d

    names = {}
    A(f"/-- The maps of {TITLE[key].split(' =')[0]}` onto its channels (transvectants, with `f12`). -/")
    for ch in CH:
        if ch not in m:
            continue
        cs = ch.rstrip("'")
        names[ch] = []
        for idx, st in enumerate(m[ch]):
            nm = f"b{key}_{cs}" + (str(idx) if len(m[ch]) > 1 else "")
            s, c, d = inner(st)
            if ch in proj:
                tgt = f"XI .{ch}"
                s = f"{proj[ch][2]}.a .{ch} ⟨({proj[ch][3]} : Fin 2), rfl⟩ ∘ₗ {s}"
                c = f"({proj[ch][2]}.ha .{ch} ⟨({proj[ch][3]} : Fin 2), rfl⟩).comp ({c})"
            else:
                tgt = f"V {d}"
            A(f"noncomputable def {nm} : {W} →ₗ[ℂ] {tgt} :=")
            AW(s)
            names[ch].append((nm, st, c, d))
    A()
    A(f"noncomputable def a{key} : ∀ x, Fin (m{key} x) → ({W} →ₗ[ℂ] XI x)")
    for ch in CH:
        if ch in m:
            A(f"  | .{ch} => ![" + ", ".join(nm for nm, _, _, _ in names[ch]) + "]")
    A(f"  | {' | '.join('.' + ch for ch in zero)} => finZeroElim")
    A()
    A(f"lemma comm_a{key} : ∀ x k, Comm ((spinH Istar {n}).tprod {cX}) (τI x) (a{key} x k)")
    for ch in CH:
        if ch in m:
            A(f"  | .{ch}, k => by")
            A("    fin_cases k")
            AW("exacts [" + ", ".join(c for _, _, c, _ in names[ch]) + "]", "    ", "      ")
    A(f"  | {' | '.join('.' + ch + ', k' for ch in zero)} => k.elim0")
    A()
    lin = {}
    for ch in CH:
        if ch not in m:
            continue
        cs = ch.rstrip("'")
        if ch in proj:
            name = proj[ch][1]
            nm, st, _, _ = names[ch][0]
            k, j = next((k, j) for k, j in tvlist(n, X) if phival(name, image(n, X, st, k, j)))
            val = phival(name, image(n, X, st, k, j))
            s, _, _ = inner(st)
            A(f"lemma ne_{nm} : {nm} ≠ 0 :=")
            AW(f"proj_ne {proj[ch][2]} .{ch} ⟨({proj[ch][3]} : Fin 2), rfl⟩ ({s}) {name} {HPHI[name]} ({tv} {n} {k} {j}) (by")
            AW(f"rw [{name}_apply, show (({s}) ({tv} {n} {k} {j})).1 = {poly_str(n, X, st, k, j)} from rfl]", "    ", "      ")
            A("    trv_num)")
            nval += 1
            lin[ch] = f"ind1 (X := XI) (a{key} .{ch}) rfl ne_{nm}"
        elif len(names[ch]) == 1:
            nm, st, _, N = names[ch][0]
            k, j = next((k, j) for k, j in tvlist(n, X) if sum(image(n, X, st, k, j).values()))
            val = sum(image(n, X, st, k, j).values())
            A(f"lemma ne_{nm} : {nm} ≠ 0 := ne_of_ev _ ({tv} {n} {k} {j}) (by")
            AW(f"rw [ev_apply, show ({nm} ({tv} {n} {k} {j})).1 = {poly_str(n, X, st, k, j)} from rfl]", "    ", "      ")
            A("    trv_num)")
            nval += 1
            lin[ch] = f"ind1 (X := XI) (a{key} .{ch}) rfl ne_{nm}"
        else:
            (nm0, st0, _, N), (nm1, st1, _, _) = names[ch]
            tvs = tvlist(n, X)
            vals0 = [sum(image(n, X, st0, k, j).values()) for k, j in tvs]
            vals1 = [sum(image(n, X, st1, k, j).values()) for k, j in tvs]
            pair = next((a, b) for a in range(len(tvs)) for b in range(a + 1, len(tvs))
                        if vals0[a] * vals1[b] - vals0[b] * vals1[a])
            ws = [tvs[pair[0]], tvs[pair[1]]]
            wl = [f"({tv} {n} {k} {j})" for k, j in ws]
            vn = {}
            for nm, st, vals in [(nm0, st0, vals0), (nm1, st1, vals1)]:
                for wi, (k, j) in enumerate(ws):
                    val = vals[pair[wi]]
                    lname = f"v{nm}_{wi}"
                    vn[(nm, wi)] = lname
                    if max(st[1:], default=0) >= 9:
                        A("set_option maxHeartbeats 1000000 in")
                    A(f"lemma {lname} : ev {N} ({nm} {wl[wi]}) = {frs(val)} := by")
                    AT(f"rw [ev_apply, show ({nm} {wl[wi]}).1 = {poly_str(n, X, st, k, j)} from rfl]", "trv_num")
                    nval += 1
            dn = f"d{key}_{cs}"
            A(f"lemma {dn} : ev {N} ({nm0} {wl[0]}) * ev {N} ({nm1} {wl[1]}) -")
            A(f"    ev {N} ({nm0} {wl[1]}) * ev {N} ({nm1} {wl[0]}) ≠ 0 := by")
            A(f"  rw [{vn[(nm0, 0)]}, {vn[(nm1, 1)]}, {vn[(nm0, 1)]}, {vn[(nm1, 0)]}]; norm_num")
            lin[ch] = f"ind2 (X := XI) (a{key} .{ch}) (ev {N}) {wl[0]} {wl[1]} rfl {dn}"
    A()
    A(f"lemma lin_a{key} : ∀ x (r : Fin (m{key} x) → ℝ), (∀ w, ∑ k, (r k : ℂ) • a{key} x k w = 0) → r = 0 := by")
    A("  intro x")
    A("  cases x")
    for ch in CH:
        if ch in lin:
            AW(f"case {ch} => exact {lin[ch]}")
    A("  all_goals exact ind0 (X := XI) _ rfl")
    A()
    A(f"/-- **{TITLE[key][1:-1]}**. -/")
    A(f"noncomputable def D{key} : Decomp ((spinH Istar {n}).tprod {cX}) τI (fun x => Fin (m{key} x)) :=")
    A(f"  decompOfM (ω := (spinH Istar {n}).tprod {cX}) irrI a{key} comm_a{key}")
    A(f"    (hind_sigma distinct (fun x _ hf => endo_real x hf) a{key} lin_a{key}) (by rw [dimM, dim_tens {sp} {frX}]; rfl)")
    A()

body_phi = "\n".join(L[:phi_end]).rstrip()
body = "\n".join(L[phi_end:]).rstrip()
tmpl = open(sys.argv[1], encoding="utf-8").read()
txt = tmpl.replace("@BODY_PHI@", body_phi).replace("@BODY_PROD@", body)
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(txt)
lines = txt.split("\n")
print(len(lines), "lines; values", nval, "; long:", [i + 1 for i, l in enumerate(lines) if len(l) > 120])
