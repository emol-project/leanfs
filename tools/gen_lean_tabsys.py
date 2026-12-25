"""Write LeanFS/TabSys<G>.lean: the certified table of a group as a `Sys`, alone and with spin.

For a group whose table is certified over `TabCertQ` (`LeanFS/Tab<G>Data.lean`, `LeanFS/Tab<G>Rep.lean`) and whose
irreps are all real (`tables/lf/<G>.json`), the module fills `TabSys.QTab` from the names of the certificate, proves
its facts (the homomorphism and the faithful family from the certificate, the other checks by `decide +kernel`) and
applies `QTab.sys` and `Table.sysSpin`.

    python tools/gen_lean_tabsys.py C2v D3 ...      (no argument: the list GROUPS)

Standard library only. The Lean symbols are made with chr so that this file is ASCII.
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "LeanFS")

# The groups of `TabCertQ` with real irreps and couplings without multiplicity (measured 2026-12-15: at most 130 s
# and 10 GB a module, D6h; the intertwining of the couplings is taken from the certificates, not checked again).
# Left out: I and Ih (couplings with multiplicity, which `TabSys.Table` does not take yet).
GROUPS = ["C1", "Ci", "Cs", "C2", "C2h", "C2v", "D2", "C3v", "D3", "C4v", "D2d", "D4",
          "C6v", "D2h", "D3d", "D3h", "D6", "D4d", "D4h", "O", "Td", "Oh", "D6h"]
# The heavy ones import each other, in this order, so that lake builds them one after another.
CHAIN = ["C6v", "D2h", "D3d", "D3h", "D6", "D4d", "D4h", "O", "Td", "Oh", "D6h"]
# The groups of `TabCertQ` with real irreps and couplings with multiplicity: an `MQTab`, an `MSys` (no spin yet).
# They come after the end of CHAIN, in this order.
GROUPS_M = ["I", "Ih"]
CHAIN_M = ["I", "Ih"]

TO = chr(0x2192)
NAT = chr(0x2115)
ALL = chr(0x2200)
TIMES = chr(0xd7)
TAU = chr(0x3c4)
OTIMES = chr(0x2297)
AND = chr(0x2227)


# Exact numbers of Z[sqrt2, sqrt3, sqrt5, i] as {m: c}: the term c sqrt(2^m0 3^m1 5^m2) i^m3 (TabCertQ.t).
PRIMES = [2, 3, 5]


def zq_mul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            c = c1 * c2
            for k, p in enumerate(PRIMES):
                if (m1 >> k) & (m2 >> k) & 1:
                    c *= p
            if (m1 >> 3) & (m2 >> 3) & 1:
                c = -c
            m = m1 ^ m2
            out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def zq_add(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def zq_sigma(a, S):
    """The automorphism that changes the sign of the generators in the bit set S (bit 3: complex conjugation)."""
    return {m: (-c if bin(m & S).count("1") % 2 else c) for m, c in a.items()}


def zq_entry(tok):
    tok = tok.strip()
    if tok == "V.z":
        return {}
    mt = re.fullmatch(r"t (\d+) [(]?(-?\d+)[)]?", tok)
    if mt:
        return {int(mt.group(1)): int(mt.group(2))}
    mt = re.fullmatch(r"ts \[(.*)\]", tok)
    if mt:
        out = {}
        for a, b in re.findall(r"[(](\d+), (-?\d+)[)]", mt.group(1)):
            out = zq_add(out, {int(a): int(b)})
        return out
    raise SystemExit("cannot read the entry %r" % tok)


def split_top(text):
    parts, depth, cur = [], 0, ""
    for ch in text:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return parts


def zq_matrix(data, name):
    mt = re.search(r"^def %s : MV [^:]*:= (.*)$" % name, data, re.M)
    body = mt.group(1).strip()
    alias = re.fullmatch(r"TabCertQ[.](\w+)[.](\w+)", body)
    if alias:
        return zq_matrix(read(os.path.join(LEAN, "Tab%sData.lean" % alias.group(1))), alias.group(2))
    assert body.startswith("![") and body.endswith("]"), name
    rows = split_top(body[2:-1])
    out = []
    for r in rows:
        r = r.strip()
        assert r.startswith("![") and r.endswith("]"), name
        out.append([zq_entry(t) for t in split_top(r[2:-1])])
    return out


def zq_lean(a):
    if not a:
        return "V.z"
    return "ts [%s]" % ", ".join("(%d, %d)" % (m, a[m]) for m in sorted(a))


def norm_witness(nu):
    """nu and w with nu * w a nonzero integer: w is the product of the other conjugates of nu."""
    gens = 0
    for m in nu:
        gens |= m
    subsets = [S for S in range(1, 16) if S & ~gens == 0]
    w = {0: 1}
    for S in subsets:
        w = zq_mul(w, zq_sigma(nu, S))
    prod = zq_mul(nu, w)
    if set(prod) - {0} or not prod.get(0):
        raise SystemExit("the norm of %s is not a nonzero integer: %s" % (nu, prod))
    return w, prod[0]


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def info(g):
    data = read(os.path.join(LEAN, "Tab%sData.lean" % g))
    rep = read(os.path.join(LEAN, "Tab%sRep.lean" % g))
    with open(os.path.join(ROOT, "tables", "lf", "%s.json" % g), encoding="utf-8") as f:
        tab = json.load(f)
    ns = re.search(r"^namespace (\S+)", data, re.M).group(1)
    if ns != "TabCertQ." + g:
        raise SystemExit("%s: the certificate is in %s, not TabCertQ" % (g, ns))
    if re.search(r"^def c[0-9]+_[0-9]+_[0-9]+_[0-9]+ :", data, re.M):
        raise SystemExit("%s: couplings with multiplicity" % g)
    if not all(i.get("real") for i in tab["irreps"]):
        raise SystemExit("%s: not all irreps are real" % g)
    n_el = int(re.search(r"^def mul [(]g h : Fin ([0-9]+)[)]", data, re.M).group(1))
    reps = {}
    for m in re.finditer(r"^def r([0-9]+) [(]g : Fin [0-9]+[)] : MV ([0-9]+) ([0-9]+)", data, re.M):
        reps[int(m.group(1))] = int(m.group(2))
    n = len(reps)
    assert sorted(reps) == list(range(n)), g
    d = [reps[i] for i in range(n)]
    cg = [tuple(int(a) for a in m.groups()) for m in re.finditer(r"^def c([0-9]+)_([0-9]+)_([0-9]+) :", data, re.M)]
    s = int(re.search(r"scW ([0-9]+) oneW", rep).group(1))
    fl = re.search(r"^theorem faithful : " + ALL + r" g h, (.*?)g = h :=", rep, re.M).group(1)
    faith = [int(a) for a in re.findall(r"Mof [(]r([0-9]+) g[)] = Mof [(]r[0-9]+ h[)] " + TO, fl)]
    assert faith, g
    for i in range(n):
        assert re.search(r"^theorem rep_%d : " % i, rep, re.M), (g, i)
    for t in cg:
        assert re.search(r"^theorem cg_%d_%d_%d :" % t, rep, re.M), (g, t)
    labels = [i["label"] for i in tab["irreps"]]
    assert len(labels) == n, g
    if tab["group"]["order"] != n_el:
        raise SystemExit("%s: order %s in the table, %s in the certificate" % (g, tab["group"]["order"], n_el))
    return dict(n_el=n_el, n=n, d=d, cg=cg, s=s, faith=faith, labels=labels)


def module(g):
    I = info(g)
    n, d, cg, N = I["n"], I["d"], I["cg"], I["n_el"]
    L = []
    w = L.append
    w("import LeanFS.TabSysQ")
    w("import LeanFS.TabSysSpin")
    w("import LeanFS.Tab%sRep" % g)
    if g in CHAIN and CHAIN.index(g) > 0:
        w("import LeanFS.TabSys%s" % CHAIN[CHAIN.index(g) - 1])
    w("")
    w("/-!")
    w("# The table `%s.json` is a system of couplings (hexpr R19 (c), the bridge)" % g)
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The certificates `Tab%sRep` (the homomorphism, a faithful family of" % g)
    w("irreps) and the checks of `TabSysQ`, run here by the kernel on the data `Tab%sData`, make the table a" % g)
    w("`TabSys.QTab` with all its facts; so `Table.sys` gives a `Sys` whose channels are the irreps %s of `%s`"
      % (", ".join(I["labels"]), g))
    w("with time reversal, and whose couplings are the matrices of the table.")
    if g in CHAIN and CHAIN.index(g) > 0:
        w("(It imports `TabSys%s` only so that the heavy modules are built one after another.)" % CHAIN[CHAIN.index(g) - 1])
    w("")
    w("* `table` : the data; `facts` : what the certificates and the checks prove;")
    w("* **`sys`** : the `Sys` of the table; **`sysSpin`** : the `Sys` of `%s %s SU(2)`." % (g, TIMES))
    w("-/")
    w("")
    w("namespace TabSys.%s" % g)
    w("")
    w("open TabCertQ TabCertQ.%s" % g)
    w("")
    w("/-- The dimensions of %s. -/" % ", ".join(I["labels"]))
    w("def d : Fin %d %s %s := ![%s]" % (n, TO, NAT, ", ".join(str(x) for x in d)))
    w("")
    w("/-- The irreps, times `%d`. -/" % I["s"])
    w("def r : %s x : Fin %d, Fin %d %s MV (d x) (d x)" % (ALL, n, N, TO))
    for i in range(n):
        w("  | %d => r%d" % (i, i))
    w("")
    w("/-- The channels of `x %s y`. -/" % OTIMES)
    w("def m (x y z : Fin %d) : Bool :=" % n)
    w("  [%s].contains (x.val, y.val, z.val)" % ", ".join("(%d, %d, %d)" % t for t in cg))
    w("")
    w("/-- The couplings, times `%d`; zero off the channels. -/" % I["s"])
    w("def c : %s x y z : Fin %d, MV (d x * d y) (d z)" % (ALL, n))
    for t in cg:
        w("  | %d, %d, %d => c%d_%d_%d" % (t + t))
    if len(cg) < n ** 3:
        w("  | _, _, _ => fun _ _ => V.z")
    w("")
    w("/-- The inverses. -/")
    w("def inv (g : Fin %d) : Fin %d := (List.finRange %d).find? (fun h => mul h g = gE) |>.getD gE" % (N, N, N))
    w("")
    w("/-- **The table `%s`.** -/" % g)
    w("def table : QTab where")
    for k, v in [("N", N), ("mul", "mul"), ("e", "gE"), ("inv", "inv"), ("n", n), ("d", "d"), ("s", I["s"]),
                 ("r", "r"), ("m", "m"), ("c", "c"), ("o", 0)]:
        w("  %s := %s" % (k, v))
    w("")
    checks = [("one", "oneCheck"), ("inv", "invCheck"), ("id", "idCheck"), ("real", "realCheck"),
              ("burn", "burnCheck"), ("chi", "chiCheckQ"), ("cgReal", "cgRealCheck"),
              ("iso", "isoCheck"), ("lab", "labCheck"), ("dim", "dimCheck")]
    for a, b in checks:
        w("theorem %s_ok : table.%s = true := by decide +kernel" % (a, b))
    w("")
    chans = set(cg)
    seq = " <;> " if n > 1 else "; "
    for x in range(n):
        fx = "%s%d, by decide%s" % (chr(0x27e8), x, chr(0x27e9))
        w("/-- The couplings of `%s %s y` intertwine (`cg_%d_<y>_<z>` of the certificate). -/" % (I["labels"][x], OTIMES, x))
        w("theorem cg%d : %s y z : Fin table.n, table.m %s y z = true %s %s g," % (x, ALL, fx, TO, ALL))
        w("    QTab.CGP (Mof (table.r %s g)) (Mof (table.r y g)) (Mof (table.c %s y z))" % (fx, fx))
        w("      (Mof (table.r z g)) table.s := by")
        w("  intro y z")
        w("  change Fin %d at y; change Fin %d at z" % (n, n))
        w("  fin_cases y%sfin_cases z" % seq)
        for y in range(n):
            for z in range(n):
                if (x, y, z) in chans:
                    w("  · intro _ g; have hc := QTab.CGP.mk ((cg_%d_%d_%d).1 g); exact hc" % (x, y, z))
                else:
                    w("  · exact fun hm => absurd hm (by decide)")
        w("")
    w("/-- **What the certificates and the checks prove.** -/")
    w("theorem facts : table.Facts where")
    w("  s_ne := by decide")
    w("  hom x g h := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g h).1" % i for i in range(n)))
    w("  faith g h hx := faithful g h %s" % " ".join("(hx (%d : Fin %d))" % (i, n) for i in I["faith"]))
    w("  unit x g := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g g).2" % i for i in range(n)))
    w("  cg x y z := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("cg%d y z" % i for i in range(n)))
    for a, _ in checks:
        w("  %s := %s_ok" % (a, a))
    w("")
    w("/-- **The `Sys` of the table `%s`**, with time reversal: the theorems on shells, CSFs and chains hold for it. -/"
      % g)
    w("noncomputable def sys : Sys (QTab.toTable facts).%s (QTab.toTable facts).L := QTab.sys facts" % TAU)
    w("")
    w("/-- **The `Sys` of `%s %s SU(2)`**: channels `(x, 2S)`, couplings the products of those of the table and of"
      % (g, TIMES))
    w("SU(2). -/")
    w("noncomputable def sysSpin := (QTab.toTable facts).sysSpin")
    w("")
    w("end TabSys.%s" % g)
    return "\n".join(L) + "\n"


def cg_files(g):
    """The modules that hold the theorems cg_<x>_<y>_<z> of g: Tab<g>Rep and Tab<g>Cg<i>, in order."""
    out = ["Tab%sRep" % g]
    i = 0
    while os.path.exists(os.path.join(LEAN, "Tab%sCg%d.lean" % (g, i))):
        out.append("Tab%sCg%d" % (g, i))
        i += 1
    return out


def conjuncts(stmt):
    """The top-level conjuncts of a statement (split at the AND sign outside parentheses)."""
    parts, depth, cur = [], 0, ""
    for ch in stmt:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == AND and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    parts.append(cur.strip())
    return parts


def proj(name, i, n):
    """The term for the conjunct i of n of the theorem name."""
    if n == 1:
        return name
    t = "(%s)" % name
    for _ in range(i):
        t = "%s.2" % t
    if i < n - 1:
        t = "%s.1" % t
    return t


def info_m(g):
    data = read(os.path.join(LEAN, "Tab%sData.lean" % g))
    rep = read(os.path.join(LEAN, "Tab%sRep.lean" % g))
    files = cg_files(g)
    cgtext = "\n".join(read(os.path.join(LEAN, f + ".lean")) for f in files)
    with open(os.path.join(ROOT, "tables", "lf", "%s.json" % g), encoding="utf-8") as f:
        tab = json.load(f)
    ns = re.search(r"^namespace (\S+)", data, re.M).group(1)
    if ns != "TabCertQ." + g:
        raise SystemExit("%s: the certificate is in %s, not TabCertQ" % (g, ns))
    if not all(i.get("real") for i in tab["irreps"]):
        raise SystemExit("%s: not all irreps are real" % g)
    n_el = int(re.search(r"^def mul [(]g h : Fin ([0-9]+)[)]", data, re.M).group(1))
    reps = {}
    for m in re.finditer(r"^def r([0-9]+) [(]g : Fin [0-9]+[)] : MV ([0-9]+) ([0-9]+)", data, re.M):
        reps[int(m.group(1))] = int(m.group(2))
    n = len(reps)
    assert sorted(reps) == list(range(n)), g
    d = [reps[i] for i in range(n)]
    copies = {}
    for m in re.finditer(r"^def c([0-9]+)_([0-9]+)_([0-9]+)(?:_([0-9]+))? :", data, re.M):
        t = tuple(int(a) for a in m.groups()[:3])
        k = 0 if m.group(4) is None else int(m.group(4))
        copies.setdefault(t, []).append((k, m.group(4) is not None))
    mult = {}
    for t, ks in copies.items():
        if [k for k, _ in sorted(ks)] != list(range(len(ks))):
            raise SystemExit("%s: copies of %s are %s" % (g, t, ks))
        if len(ks) == 1 and ks[0][1]:
            raise SystemExit("%s: one copy of %s with a copy number" % (g, t))
        mult[t] = len(ks)
    if max(mult.values()) < 2:
        raise SystemExit("%s: no multiplicity, use the other mode" % g)
    nus = {}
    for t, mt in mult.items():
        for k in range(mt):
            name = ("c%d_%d_%d" % t) if mt == 1 else ("c%d_%d_%d_%d" % (t + (k,)))
            cm = zq_matrix(data, name)
            nu = {}
            for row in cm:
                nu = zq_add(nu, zq_mul(zq_sigma(row[0], 8), row[0]))
            w, nN = norm_witness(nu)
            nus[t + (k,)] = (nu, w, nN)
    access = {}
    for t, mt in mult.items():
        m = re.search(r"^theorem cg_%d_%d_%d :(.*?):=" % t, cgtext, re.M | re.S)
        if not m:
            raise SystemExit("%s: no theorem cg_%d_%d_%d" % ((g,) + t))
        parts = conjuncts(" ".join(m.group(1).split()))
        name = "cg_%d_%d_%d" % t
        cname = (lambda k: "c%d_%d_%d" % t) if mt == 1 else (lambda k: "c%d_%d_%d_%d" % (t + (k,)))
        acc = []
        for k in range(mt):
            hits = [i for i, q in enumerate(parts) if q.startswith("(" + ALL + " g,") and ("Mof %s " % cname(k)) in q]
            if len(hits) != 1:
                raise SystemExit("%s: copy %d of %s not found once in %s" % (g, k, t, name))
            acc.append(proj(name, hits[0], len(parts)))
        access[t] = acc
    s = int(re.search(r"scW ([0-9]+) oneW", rep).group(1))
    fl = re.search(r"^theorem faithful : " + ALL + r" g h, (.*?)g = h :=", rep, re.M).group(1)
    faith = [int(a) for a in re.findall(r"Mof [(]r([0-9]+) g[)] = Mof [(]r[0-9]+ h[)] " + TO, fl)]
    assert faith, g
    for i in range(n):
        assert re.search(r"^theorem rep_%d : " % i, rep, re.M), (g, i)
    labels = [i["label"] for i in tab["irreps"]]
    assert len(labels) == n, g
    if tab["group"]["order"] != n_el:
        raise SystemExit("%s: order %s in the table, %s in the certificate" % (g, tab["group"]["order"], n_el))
    return dict(n_el=n_el, n=n, d=d, mult=mult, access=access, nus=nus, s=s, faith=faith, labels=labels, files=files)


# Burnside for the groups with multiplicity is split into rows, the rows into modules of at most this weight
# (N * d^3 per row of an irrep of dimension d; I: 60 * 125 for a row of H, about 36 s; the whole of I took 300 s
# and 30 GB in one module).
BURN_BUDGET = 15000


def burn_chunks(I):
    rows = [(x, i) for x in range(I["n"]) for i in range(I["d"][x])]
    chunks, cur, wt = [], [], 0
    for x, i in rows:
        c = I["n_el"] * I["d"][x] ** 3
        if cur and wt + c > BURN_BUDGET:
            chunks.append(cur)
            cur, wt = [], 0
        cur.append((x, i))
        wt += c
    if cur:
        chunks.append(cur)
    return chunks


def module_m_tab(g, I):
    n, d, mult, N = I["n"], I["d"], I["mult"], I["n_el"]
    L = []
    w = L.append
    w("import LeanFS.TabSysQ")
    w("import LeanFS.Tab%sData" % g)
    prev = CHAIN[-1] if CHAIN_M.index(g) == 0 else CHAIN_M[CHAIN_M.index(g) - 1]
    w("import LeanFS.TabSys%s" % prev)
    w("")
    w("/-!")
    w("# The table `%s.json` as a `TabSys.MQTab`: the data (hexpr R19 (c), the bridge)" % g)
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The names of the certificate `Tab%sData` put together as an `MQTab`," % g)
    w("with the norms of the copies and the witnesses that they are not zero. The checks are in `TabSys%sBurn<k>`" % g)
    w("(Burnside, row by row) and `TabSys%s`." % g)
    w("(It imports `TabSys%s` only so that the heavy modules are built one after another.)" % prev)
    w("-/")
    w("")
    w("namespace TabSys.%s" % g)
    w("")
    w("open TabCertQ TabCertQ.%s" % g)
    w("")
    w("/-- The dimensions of %s. -/" % ", ".join(I["labels"]))
    w("def d : Fin %d %s %s := ![%s]" % (n, TO, NAT, ", ".join(str(x) for x in d)))
    w("")
    w("/-- The irreps, times `%d`. -/" % I["s"])
    w("def r : %s x : Fin %d, Fin %d %s MV (d x) (d x)" % (ALL, n, N, TO))
    for i in range(n):
        w("  | %d => r%d" % (i, i))
    w("")
    w("/-- The number of copies of `z` in `x %s y`. -/" % OTIMES)
    w("def mT : List ((%s %s %s %s %s) %s %s) :=" % (NAT, TIMES, NAT, TIMES, NAT, TIMES, NAT))
    w("  [%s]" % ", ".join("((%d, %d, %d), %d)" % (t + (mult[t],)) for t in sorted(mult)))
    w("")
    w("def m (x y z : Fin %d) : %s := (mT.lookup (x.val, y.val, z.val)).getD 0" % (n, NAT))
    w("")
    w("/-- The copies, times `%d`; zero off the channels. -/" % I["s"])
    w("def c : %s x y z : Fin %d, %s %s MV (d x * d y) (d z)" % (ALL, n, NAT, TO))
    for t in sorted(mult):
        if mult[t] == 1:
            w("  | %d, %d, %d, 0 => c%d_%d_%d" % (t + t))
        else:
            for k in range(mult[t]):
                w("  | %d, %d, %d, %d => c%d_%d_%d_%d" % (t + (k,) + t + (k,)))
    w("  | _, _, _, _ => fun _ _ => V.z")
    w("")
    for fld, doc, ty, idx in [("nu", "The norms of the copies, times `%d`: `c_k^H c_k = nu k`." % (I["s"] ** 2), "V", 0),
                              ("nw", "Witnesses: `nu k * nw k = nN k`, the product of the conjugates of `nu k`.", "V", 1),
                              ("nN", "The integers `nu k * nw k`.", chr(0x2124), 2)]:
        w("/-- %s -/" % doc)
        w("def %s : Fin %d %s Fin %d %s Fin %d %s %s %s %s" % (fld, n, TO, n, TO, n, TO, NAT, TO, ty))
        for key in sorted(I["nus"]):
            v = I["nus"][key][idx]
            w("  | %d, %d, %d, %d => %s" % (key + ((zq_lean(v) if idx < 2 else "(%d)" % v),)))
        w("  | _, _, _, _ => %s" % ("V.z" if idx < 2 else "0"))
        w("")
    w("/-- The inverses. -/")
    w("def inv (g : Fin %d) : Fin %d := (List.finRange %d).find? (fun h => mul h g = gE) |>.getD gE" % (N, N, N))
    w("")
    w("/-- **The table `%s`.** -/" % g)
    w("def table : MQTab where")
    for k, v in [("N", N), ("mul", "mul"), ("e", "gE"), ("inv", "inv"), ("n", n), ("d", "d"), ("s", I["s"]),
                 ("r", "r"), ("m", "m"), ("c", "c"), ("nu", "nu"), ("nw", "nw"), ("nN", "nN")]:
        w("  %s := %s" % (k, v))
    w("")
    w("end TabSys.%s" % g)
    return "\n".join(L) + "\n"


def module_m_burn(g, I, k, chunk):
    LA, RA = chr(0x27e8), chr(0x27e9)
    L = []
    w = L.append
    w("import LeanFS.TabSys%s%s" % (g, "Tab" if k == 0 else "Burn%d" % (k - 1)))
    w("")
    w("/-!")
    w("# Burnside for the table `%s`, part %d (hexpr R19 (c), the bridge)" % (g, k))
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The rows %s of `burnCheck`, each checked by the kernel; the rows are"
      % ", ".join("(%s, %d)" % (I["labels"][x], i) for x, i in chunk))
    w("split into modules to keep the memory of one module small.")
    w("-/")
    w("")
    w("namespace TabSys.%s" % g)
    w("")
    for x, i in chunk:
        w("set_option maxHeartbeats 0 in")
        w("theorem burn_%d_%d : table.burnRow %s%d, by decide%s %s%d, by decide%s = true := by decide +kernel"
          % (x, i, LA, x, RA, LA, i, RA))
        w("")
    w("end TabSys.%s" % g)
    return "\n".join(L) + "\n"


def module_m(g, I, nburn):
    n, d, mult = I["n"], I["d"], I["mult"]
    L = []
    w = L.append
    w("import LeanFS.TabSys%sBurn%d" % (g, nburn - 1))
    w("import LeanFS.%s" % I["files"][-1])
    w("")
    w("/-!")
    w("# The table `%s.json` is a system of couplings with multiplicity (hexpr R19 (c), the bridge)" % g)
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The certificates `Tab%sRep` (the homomorphism, a faithful family of" % g)
    w("irreps), the theorems `cg_<x>_<y>_<z>` (one conjunct per copy) and the checks of `TabSysQ`, run by the kernel")
    w("here and in `TabSys%sBurn<k>` on the data `TabSys%sTab`, make the table a `TabSys.MQTab` with all its facts;" % (g, g))
    w("so `MTable.msys` gives an `MSys` whose channels are the irreps %s of `%s` with time reversal, and whose"
      % (", ".join(I["labels"]), g))
    w("couplings are the matrices of the table (orthogonal copies with the norms `nu`), %d channels with two copies."
      % sum(1 for v in mult.values() if v == 2))
    w("")
    w("* `facts` : what the certificates and the checks prove;")
    w("* **`msys`** : the `MSys` of the table.")
    w("-/")
    w("")
    w("namespace TabSys.%s" % g)
    w("")
    w("open TabCertQ TabCertQ.%s" % g)
    w("")
    checks = [("one", "oneCheck"), ("inv", "invCheck"), ("id", "idCheck"), ("real", "realCheck"),
              ("chi", "chiCheckQ"), ("cgReal", "cgRealCheck"), ("iso", "isoCheck"), ("nu", "nuCheck"),
              ("dim", "dimCheck")]
    for a, b in checks:
        w("set_option maxHeartbeats 0 in")
        w("theorem %s_ok : table.%s = true := by decide +kernel" % (a, b))
    w("")
    LA, RA = chr(0x27e8), chr(0x27e9)
    for x in range(n):
        w("theorem burnR%d : %s i, table.burnRow %s%d, by decide%s i = true := by" % (x, ALL, LA, x, RA))
        w("  intro i")
        w("  change Fin %d at i" % d[x])
        w("  fin_cases i")
        w("  exacts [%s]" % ", ".join("burn_%d_%d" % (x, i) for i in range(d[x])))
        w("")
    w("/-- Burnside, from the rows. -/")
    w("theorem burn_ok : table.burnCheck = true := by")
    w("  refine allF_of_forall fun x => ?_")
    w("  change Fin %d at x" % n)
    w("  fin_cases x")
    w("  exacts [%s]" % ", ".join("allF_of_forall burnR%d" % x for x in range(n)))
    w("")
    seq = " <;> " if n > 1 else "; "
    for x in range(n):
        fx = "%s%d, by decide%s" % (LA, x, RA)
        w("/-- The copies of `%s %s y` intertwine (`cg_%d_<y>_<z>` of the certificate). -/" % (I["labels"][x], OTIMES, x))
        w("theorem cg%d : %s y z (k : Fin (table.m %s y z)) g," % (x, ALL, fx))
        w("    QTab.CGP (Mof (table.r %s g)) (Mof (table.r y g)) (Mof (table.c %s y z k))" % (fx, fx))
        w("      (Mof (table.r z g)) table.s := by")
        w("  intro y z")
        w("  change Fin %d at y; change Fin %d at z" % (n, n))
        w("  fin_cases y%sfin_cases z" % seq)
        for y in range(n):
            for z in range(n):
                t = (x, y, z)
                mt = mult.get(t, 0)
                if mt == 0:
                    w("  · intro k; exact Fin.elim0 k")
                    continue
                w("  · intro k g")
                w("    rcases k with %s%s, hk%s" % (LA, " | ".join(["_"] * mt + ["k"]), RA))
                for acc in I["access"][t]:
                    w("    · have hc := QTab.CGP.mk (%s g); exact hc" % acc)
                w("    · change _ < %d at hk; omega" % mt)
        w("")
    w("/-- **What the certificates and the checks prove.** -/")
    w("theorem facts : table.Facts where")
    w("  s_ne := by decide")
    w("  hom x g h := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g h).1" % i for i in range(n)))
    w("  faith g h hx := faithful g h %s" % " ".join("(hx (%d : Fin %d))" % (i, n) for i in I["faith"]))
    w("  unit x g := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g g).2" % i for i in range(n)))
    w("  cg x y z := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("cg%d y z" % i for i in range(n)))
    for a, _ in checks + [("burn", "")]:
        w("  %s := %s_ok" % (a, a))
    w("")
    w("/-- **The `MSys` of the table `%s`**, with time reversal: the recoupling numbers and the 9-%s with" % (g, chr(0x393)))
    w("multiplicity (`NineMult`) hold for it. -/")
    w("noncomputable def msys : MSys (MQTab.toMTable facts).%s (MQTab.toMTable facts).L := MQTab.msys facts" % TAU)
    w("")
    w("end TabSys.%s" % g)
    return "\n".join(L) + "\n"


def modules_m(g):
    """The modules of a group with multiplicity: name -> text."""
    I = info_m(g)
    chunks = burn_chunks(I)
    out = {"TabSys%sTab" % g: module_m_tab(g, I)}
    for k, ch in enumerate(chunks):
        out["TabSys%sBurn%d" % (g, k)] = module_m_burn(g, I, k, ch)
    out["TabSys%s" % g] = module_m(g, I, len(chunks))
    return out


# The double groups of `TabCertQ` whose irreps all have a time-reversal matrix (Wigner's type (a) for all of
# them): a `TabSys.MTQTab`, an `MSys` with D = R (R30 step 2). Built after the end of CHAIN_M, in this order.
GROUPS_T = ["C2v", "D2", "C4v", "D2d", "C6v", "D3h", "D6", "D2h", "D4h", "D6h", "O", "Td", "Oh"]

LA, RA = chr(0x27e8), chr(0x27e9)


def t_entry(v, s):
    """An entry 0, +-1, +-i of a time-reversal matrix, times s, as a number of Z[sqrt2, sqrt3, sqrt5, i]."""
    if isinstance(v, list):
        re_, im = float(v[0]), float(v[1])
    else:
        re_, im = float(v), 0.0
    for z, out in [((0, 0), {}), ((1, 0), {0: s}), ((-1, 0), {0: -s}), ((0, 1), {8: s}), ((0, -1), {8: -s})]:
        if abs(re_ - z[0]) < 1e-12 and abs(im - z[1]) < 1e-12:
            return out
    raise SystemExit("time-reversal entry %r is not 0, +-1, +-i" % (v,))


def info_t(g):
    gs = g + "Star"
    data = read(os.path.join(LEAN, "Tab%sData.lean" % gs))
    rep = read(os.path.join(LEAN, "Tab%sRep.lean" % gs))
    files = cg_files(gs)
    cgtext = "\n".join(read(os.path.join(LEAN, f + ".lean")) for f in files)
    with open(os.path.join(ROOT, "tables", "lf", "%s_double.json" % g), encoding="utf-8") as f:
        tab = json.load(f)
    ns = re.search(r"^namespace (\S+)", data, re.M).group(1)
    if ns != "TabCertQ." + gs:
        raise SystemExit("%s: the certificate is in %s, not TabCertQ" % (gs, ns))
    if any(i.get("T") is None for i in tab["irreps"]):
        raise SystemExit("%s: an irrep without a time-reversal matrix" % gs)
    n_el = int(re.search(r"^def mul [(]g h : Fin ([0-9]+)[)]", data, re.M).group(1))
    reps = {}
    for m in re.finditer(r"^def r([0-9]+) [(]g : Fin [0-9]+[)] : MV ([0-9]+) ([0-9]+)", data, re.M):
        reps[int(m.group(1))] = int(m.group(2))
    n = len(reps)
    assert sorted(reps) == list(range(n)), gs
    d = [reps[i] for i in range(n)]
    labels = [i["label"] for i in tab["irreps"]]
    assert len(labels) == n, gs
    dl = re.search(r"Irreps (`0` = .*?); dimensions", " ".join(data.split()))
    cert_labels = re.findall(r"`[0-9]+` = ([^,]+)", dl.group(1))
    if cert_labels != labels:
        raise SystemExit("%s: labels %s in the certificate, %s in the table" % (gs, cert_labels, labels))
    copies = {}
    for m in re.finditer(r"^def c([0-9]+)_([0-9]+)_([0-9]+)(?:_([0-9]+))? :", data, re.M):
        t = tuple(int(a) for a in m.groups()[:3])
        k = 0 if m.group(4) is None else int(m.group(4))
        copies.setdefault(t, []).append((k, m.group(4) is not None))
    mult = {}
    for t, ks in copies.items():
        if [k for k, _ in sorted(ks)] != list(range(len(ks))):
            raise SystemExit("%s: copies of %s are %s" % (gs, t, ks))
        if len(ks) == 1 and ks[0][1]:
            raise SystemExit("%s: one copy of %s with a copy number" % (gs, t))
        mult[t] = len(ks)
    nus = {}
    for t, mt in mult.items():
        for k in range(mt):
            name = ("c%d_%d_%d" % t) if mt == 1 else ("c%d_%d_%d_%d" % (t + (k,)))
            cm = zq_matrix(data, name)
            nu = {}
            for row in cm:
                nu = zq_add(nu, zq_mul(zq_sigma(row[0], 8), row[0]))
            w, nN = norm_witness(nu)
            nus[t + (k,)] = (nu, w, nN)
    access = {}
    for t, mt in mult.items():
        m = re.search(r"^theorem cg_%d_%d_%d :(.*?):=" % t, cgtext, re.M | re.S)
        if not m:
            raise SystemExit("%s: no theorem cg_%d_%d_%d" % ((gs,) + t))
        parts = conjuncts(" ".join(m.group(1).split()))
        name = "cg_%d_%d_%d" % t
        cname = (lambda k: "c%d_%d_%d" % t) if mt == 1 else (lambda k: "c%d_%d_%d_%d" % (t + (k,)))
        acc = []
        for k in range(mt):
            hits = [i for i, q in enumerate(parts) if q.startswith("(" + ALL + " g,") and ("Mof %s " % cname(k)) in q]
            if len(hits) != 1:
                raise SystemExit("%s: copy %d of %s not found once in %s" % (gs, k, t, name))
            acc.append(proj(name, hits[0], len(parts)))
        access[t] = acc
    s = int(re.search(r"scW ([0-9]+) oneW", rep).group(1))
    fl = re.search(r"^theorem faithful : " + ALL + r" g h, (.*?)g = h :=", rep, re.M).group(1)
    faith = [int(a) for a in re.findall(r"Mof [(]r([0-9]+) g[)] = Mof [(]r[0-9]+ h[)] " + TO, fl)]
    assert faith, gs
    for i in range(n):
        assert re.search(r"^theorem rep_%d : " % i, rep, re.M), (gs, i)
    if tab["group"]["order"] != n_el:
        raise SystemExit("%s: order %s in the table, %s in the certificate" % (gs, tab["group"]["order"], n_el))
    A = [[[t_entry(v, s) for v in row] for row in i["T"]] for i in tab["irreps"]]
    for x in range(n):
        assert len(A[x]) == d[x] and all(len(row) == d[x] for row in A[x]), (gs, x)
    return dict(g=g, gs=gs, n_el=n_el, n=n, d=d, mult=mult, access=access, nus=nus, s=s, faith=faith,
                labels=labels, files=files, A=A)


def prev_t(g):
    i = GROUPS_T.index(g)
    return "TabSys%s" % (CHAIN_M[-1] if i == 0 else GROUPS_T[i - 1] + "Star")


# The checks of time reversal and of the copies run row by row (one irrep x at a time) in modules of at most this
# weight (Oh*: one module for all of them took more than 30 GB, 2026-12-15).
ROW_BUDGET = 25000


def row_weight(I, x):
    d = I["d"]
    w = I["n_el"] * d[x] ** 3
    for (a, y, z), m in I["mult"].items():
        if a == x:
            w += m * m * (d[x] * d[y]) * d[z] * (d[x] * d[y] + d[z])
    return w


def row_chunks(I):
    chunks, cur, wt = [], [], 0
    for x in range(I["n"]):
        c = row_weight(I, x)
        if cur and wt + c > ROW_BUDGET:
            chunks.append(cur)
            cur, wt = [], 0
        cur.append(x)
        wt += c
    if cur:
        chunks.append(cur)
    return chunks


def module_rows(gs, I, k, chunk, prev, rows):
    """The module TabSys<gs>Row<k>: the rows `chunk` of the checks `rows` (pairs (name, function))."""
    L = []
    w = L.append
    w("import LeanFS.%s" % prev)
    w("")
    w("/-!")
    w("# The checks by rows for the table `%s`, part %d (hexpr R30, step 2)" % (gs, k))
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The rows %s of %s, each checked by the kernel; the rows are split"
      % (", ".join(I["labels"][x] for x in chunk), ", ".join("`%s`" % f for _, f in rows)))
    w("into modules to keep the memory of one module small.")
    w("-/")
    w("")
    w("namespace TabSys.%s" % gs)
    w("")
    for x in chunk:
        for nm, f in rows:
            w("set_option maxHeartbeats 0 in")
            w("theorem %s_%d : table.%s %s%d, by decide%s = true := by decide +kernel" % (nm, x, f, LA, x, RA))
            w("")
    w("end TabSys.%s" % gs)
    return "\n".join(L) + "\n"


def rows_assembly(w, I, name, check, lemma, rows_name):
    n = I["n"]
    w("/-- `%s`, from the rows. -/" % check)
    w("theorem %s_ok : table.%s = true := %s fun x => by" % (name, check, lemma))
    w("  change Fin %d at x" % n)
    w("  fin_cases x")
    w("  exacts [%s]" % ", ".join("%s_%d" % (rows_name, x) for x in range(n)))
    w("")


# The direct checks and the intertwining proofs of the main module go to modules of their own (Oh*: the main module
# with all of them took more than 30 GB, 2026-12-15): TabSys<gs>Chk, then TabSys<gs>Cg<k> with at most this many
# copies, then the main module, which only puts the facts together.
CG_BUDGET = 75


def split_main(gs, I, text, prev):
    """Split the text of the main module into TabSys<gs>Chk, TabSys<gs>Cg<k> and TabSys<gs>: name -> text."""
    head, rest = text.split("\nnamespace TabSys.%s\n" % gs, 1)
    body, foot = rest.rsplit("\nend TabSys.%s\n" % gs, 1)
    opener = "open TabCertQ TabCertQ.%s" % gs
    assert body.lstrip("\n").startswith(opener), gs
    body = body.lstrip("\n")[len(opener):]
    blocks = [b for b in body.split("\n\n") if b.strip()]
    chk, cgs, main = [], [], []
    for b in blocks:
        b = b.strip("\n")
        if b.startswith("set_option maxHeartbeats 0 in") and "by decide +kernel" in b:
            ls = b.split("\n")
            assert len(ls) % 2 == 0, gs
            chk += ["\n".join(ls[i:i + 2]) for i in range(0, len(ls), 2)]
        elif b.startswith("/-- The copies of"):
            cgs.append("set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n" + b)
        else:
            main.append(b)
    cert = I["files"][-1]

    def module(imports, title, blocks_):
        L = ["import LeanFS.%s" % m for m in imports] + ["", "/-!", "# %s" % title, "",
             "Written by `tools/gen_lean_tabsys.py`; part of the modules of `TabSys%s`, split to keep the memory of one" % gs,
             "module small.", "-/", "", "namespace TabSys.%s" % gs, "", opener, ""]
        for b in blocks_:
            L += [b, ""]
        L += ["end TabSys.%s" % gs]
        return "\n".join(L) + "\n"

    out = {}
    last = prev
    for k, b in enumerate(chk):
        name = "TabSys%sChk%d" % (gs, k)
        out[name] = module([last], "A direct check of the table `%s`, part %d (hexpr R30, step 2)" % (gs, k), [b])
        last = name
    chunks, cur, wt = [], [], 0
    for b in cgs:
        c = b.count("have hc :=")
        if cur and wt + c > CG_BUDGET:
            chunks.append(cur)
            cur, wt = [], 0
        cur.append(b)
        wt += c
    if cur:
        chunks.append(cur)
    for k, ch in enumerate(chunks):
        name = "TabSys%sCg%d" % (gs, k)
        out[name] = module([last, cert], "The intertwining of the copies of the table `%s`, part %d (hexpr R30, step 2)"
                           % (gs, k), ch)
        last = name
    L = [l for l in head.split("\n") if not l.startswith("import ")]
    mtext = "\n".join(["import LeanFS.%s" % last] + L) + "\nnamespace TabSys.%s\n\n%s\n\n" % (gs, opener)
    mtext += "\n\n".join(main) + "\n\nend TabSys.%s\n" % gs
    out["TabSys%s" % gs] = mtext
    return out


def module_t_tab(I):
    g, gs = I["g"], I["gs"]
    n, d, mult, N = I["n"], I["d"], I["mult"], I["n_el"]
    L = []
    w = L.append
    w("import LeanFS.TabSysTimeQ")
    w("import LeanFS.Tab%sData" % gs)
    w("import LeanFS.%s" % prev_t(g))
    w("")
    w("/-!")
    w("# The table `%s_double.json` as a `TabSys.MTQTab`: the data (hexpr R30, step 2)" % g)
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The names of the certificate `Tab%sData` put together as an `MTQTab`," % gs)
    w("with the time-reversal matrices of the table (times the scale), the norms of the copies and the witnesses that")
    w("they are not zero. The checks are in `TabSys%sBurn<k>` (Burnside, row by row) and `TabSys%s`." % (gs, gs))
    w("(It imports `%s` only so that the heavy modules are built one after another.)" % prev_t(g))
    w("-/")
    w("")
    w("namespace TabSys.%s" % gs)
    w("")
    w("open TabCertQ TabCertQ.%s" % gs)
    w("")
    w("/-- The dimensions of %s. -/" % ", ".join(I["labels"]))
    w("def d : Fin %d %s %s := ![%s]" % (n, TO, NAT, ", ".join(str(x) for x in d)))
    w("")
    w("/-- The irreps, times `%d`. -/" % I["s"])
    w("def r : %s x : Fin %d, Fin %d %s MV (d x) (d x)" % (ALL, n, N, TO))
    for i in range(n):
        w("  | %s%d, _%s => r%d" % (LA, i, RA, i))
    w("  | %s_ + %d, h%s => absurd h (by omega)" % (LA, n, RA))
    w("")
    for x in range(n):
        w("/-- Time reversal on %s, times `%d`. -/" % (I["labels"][x], I["s"]))
        w("def a%d : MV %d %d := ![%s]" % (x, d[x], d[x], ", ".join(
            "![%s]" % ", ".join(zq_lean(v) for v in row) for row in I["A"][x])))
        w("")
    w("/-- The time-reversal matrices, times `%d`. -/" % I["s"])
    w("def a : %s x : Fin %d, MV (d x) (d x)" % (ALL, n))
    for i in range(n):
        w("  | %s%d, _%s => a%d" % (LA, i, RA, i))
    w("  | %s_ + %d, h%s => absurd h (by omega)" % (LA, n, RA))
    w("")
    w("/-- The number of copies of `z` in `x %s y`. -/" % OTIMES)
    w("def mT : List ((%s %s %s %s %s) %s %s) :=" % (NAT, TIMES, NAT, TIMES, NAT, TIMES, NAT))
    w("  [%s]" % ", ".join("((%d, %d, %d), %d)" % (t + (mult[t],)) for t in sorted(mult)))
    w("")
    w("def m (x y z : Fin %d) : %s := (mT.lookup (x.val, y.val, z.val)).getD 0" % (n, NAT))
    w("")
    w("/-- The copies, times `%d`; zero off the channels. -/" % I["s"])
    w("def c : %s x y z : Fin %d, %s %s MV (d x * d y) (d z)" % (ALL, n, NAT, TO))
    for t in sorted(mult):
        if mult[t] == 1:
            w("  | %d, %d, %d, 0 => c%d_%d_%d" % (t + t))
        else:
            for k in range(mult[t]):
                w("  | %d, %d, %d, %d => c%d_%d_%d_%d" % (t + (k,) + t + (k,)))
    w("  | _, _, _, _ => fun _ _ => V.z")
    w("")
    for fld, doc, ty, idx in [("nu", "The norms of the copies, times `%d`: `c_k^H c_k = nu k`." % (I["s"] ** 2), "V", 0),
                              ("nw", "Witnesses: `nu k * nw k = nN k`, the product of the conjugates of `nu k`.", "V", 1),
                              ("nN", "The integers `nu k * nw k`.", chr(0x2124), 2)]:
        w("/-- %s -/" % doc)
        w("def %s : Fin %d %s Fin %d %s Fin %d %s %s %s %s" % (fld, n, TO, n, TO, n, TO, NAT, TO, ty))
        for key in sorted(I["nus"]):
            v = I["nus"][key][idx]
            w("  | %d, %d, %d, %d => %s" % (key + ((zq_lean(v) if idx < 2 else "(%d)" % v),)))
        w("  | _, _, _, _ => %s" % ("V.z" if idx < 2 else "0"))
        w("")
    w("/-- The inverses. -/")
    w("def inv (g : Fin %d) : Fin %d := (List.finRange %d).find? (fun h => mul h g = gE) |>.getD gE" % (N, N, N))
    w("")
    w("/-- **The table `%s*` with time reversal.** -/" % g)
    w("def table : MTQTab where")
    for k, v in [("N", N), ("mul", "mul"), ("e", "gE"), ("inv", "inv"), ("n", n), ("d", "d"), ("s", I["s"]),
                 ("r", "r"), ("m", "m"), ("c", "c"), ("nu", "nu"), ("nw", "nw"), ("nN", "nN"), ("a", "a")]:
        w("  %s := %s" % (k, v))
    w("")
    w("end TabSys.%s" % gs)
    return "\n".join(L) + "\n"


def module_t(I, nburn, nrow):
    g, gs = I["g"], I["gs"]
    n, d, mult = I["n"], I["d"], I["mult"]
    L = []
    w = L.append
    w("import LeanFS.TabSys%sRow%d" % (gs, nrow - 1))
    w("import LeanFS.%s" % I["files"][-1])
    w("")
    w("/-!")
    w("# The double group `%s_double.json` with time reversal is a system of couplings (hexpr R30, step 2)" % g)
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The certificates `Tab%sRep` (the homomorphism, a faithful family of" % gs)
    w("irreps), the theorems `cg_<x>_<y>_<z>` (one conjunct per copy) and the checks of `TabSysTimeQ`, run by the kernel")
    w("here and in `TabSys%sBurn<k>`, `TabSys%sRow<k>` on the data `TabSys%sTab`, make the table a `TabSys.MTQTab` with"
      % (gs, gs, gs))
    w("all its facts;")
    w("so `TMTable.msys` gives an `MSys` (`D = %s`) whose channels are the irreps %s of `%s*` with time reversal"
      % (chr(0x211d), ", ".join(I["labels"]), g))
    w("`v %s A v%s` (the matrices `T` of the table), and whose couplings are the matrices of the table, in real form."
      % (chr(0x21a6), chr(0x304)))
    nm = sum(1 for v in mult.values() if v > 1)
    if nm:
        w("%d channels with more than one copy." % nm)
    w("")
    w("* `facts` : what the certificates and the checks prove;")
    w("* **`msys`** : the `MSys` of the table.")
    w("-/")
    w("")
    w("namespace TabSys.%s" % gs)
    w("")
    w("open TabCertQ TabCertQ.%s" % gs)
    w("")
    checks = [("one", "oneCheck"), ("inv", "invCheck"), ("id", "idCheck"), ("chi", "chiCheckQ"),
              ("tsq", "tsqCheck")]
    for a, b in checks:
        w("set_option maxHeartbeats 0 in")
        w("theorem %s_ok : table.%s = true := by decide +kernel" % (a, b))
    w("")
    rows_assembly(w, I, "tcomm", "tcommCheck", "table.tcomm_of_rows", "tcomm")
    rows_assembly(w, I, "cgT", "cgTCheck", "table.cgT_of_rows", "cgT")
    rows_assembly(w, I, "iso", "isoCheck", "MQTab.iso_of_rows (Q := table.toMQTab)", "iso")
    rows_assembly(w, I, "nu", "nuCheck", "MQTab.nu_of_rows (Q := table.toMQTab)", "nu")
    rows_assembly(w, I, "dim", "dimCheck", "MQTab.dim_of_rows (Q := table.toMQTab)", "dim")
    checks = checks + [("tcomm", ""), ("cgT", ""), ("iso", ""), ("nu", ""), ("dim", "")]
    for x in range(n):
        w("theorem burnR%d : %s i, table.burnRow %s%d, by decide%s i = true := by" % (x, ALL, LA, x, RA))
        w("  intro i")
        w("  change Fin %d at i" % d[x])
        w("  fin_cases i")
        w("  exacts [%s]" % ", ".join("burn_%d_%d" % (x, i) for i in range(d[x])))
        w("")
    w("/-- Burnside, from the rows. -/")
    w("theorem burn_ok : table.burnCheck = true := by")
    w("  refine allF_of_forall fun x => ?_")
    w("  change Fin %d at x" % n)
    w("  fin_cases x")
    w("  exacts [%s]" % ", ".join("allF_of_forall burnR%d" % x for x in range(n)))
    w("")
    seq = " <;> " if n > 1 else "; "
    for x in range(n):
        fx = "%s%d, by decide%s" % (LA, x, RA)
        w("/-- The copies of `%s %s y` intertwine (`cg_%d_<y>_<z>` of the certificate). -/" % (I["labels"][x], OTIMES, x))
        w("theorem cg%d : %s y z (k : Fin (table.m %s y z)) g," % (x, ALL, fx))
        w("    QTab.CGP (Mof (table.r %s g)) (Mof (table.r y g)) (Mof (table.c %s y z k))" % (fx, fx))
        w("      (Mof (table.r z g)) table.s := by")
        w("  intro y z")
        w("  change Fin %d at y; change Fin %d at z" % (n, n))
        w("  fin_cases y%sfin_cases z" % seq)
        for y in range(n):
            for z in range(n):
                t = (x, y, z)
                mt = mult.get(t, 0)
                if mt == 0:
                    w("  · intro k; exact Fin.elim0 k")
                    continue
                w("  · intro k g")
                w("    rcases k with %s%s, hk%s" % (LA, " | ".join(["_"] * mt + ["k"]), RA))
                for acc in I["access"][t]:
                    w("    · have hc := QTab.CGP.mk (%s g); exact hc" % acc)
                w("    · change _ < %d at hk; omega" % mt)
        w("")
    w("/-- **What the certificates and the checks prove.** -/")
    w("theorem facts : table.Facts where")
    w("  s_ne := by decide")
    w("  hom x g h := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g h).1" % i for i in range(n)))
    w("  faith g h hx := faithful g h %s" % " ".join("(hx (%d : Fin %d))" % (i, n) for i in I["faith"]))
    w("  unit x g := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g g).2" % i for i in range(n)))
    w("  cg x y z := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("cg%d y z" % i for i in range(n)))
    for a, _ in checks + [("burn", "")]:
        w("  %s := %s_ok" % (a, a))
    w("")
    w("/-- **The `MSys` of the double group `%s*`** with time reversal (`D = %s`): the recoupling numbers and the"
      % (g, chr(0x211d)))
    w("9-%s with multiplicity (`NineMult`) hold for it. -/" % chr(0x393))
    w("noncomputable def msys : MSys (MTQTab.toTMTable facts).%s (MTQTab.toTMTable facts).L := MTQTab.msys facts" % TAU)
    w("")
    w("end TabSys.%s" % gs)
    return "\n".join(L) + "\n"


def modules_t(g):
    """The modules of a double group with time reversal: name -> text."""
    I = info_t(g)
    chunks = burn_chunks(I)
    gs = I["gs"]
    out = {"TabSys%sTab" % gs: module_t_tab(I)}
    for k, ch in enumerate(chunks):
        out["TabSys%sBurn%d" % (gs, k)] = module_m_burn(gs, I, k, ch)
    rch = row_chunks(I)
    rows = [("tcomm", "tcommRow"), ("cgT", "cgTRow"), ("iso", "isoRow"), ("nu", "nuRow"), ("dim", "dimRow")]
    for k, ch in enumerate(rch):
        prev = "TabSys%sBurn%d" % (gs, len(chunks) - 1) if k == 0 else "TabSys%sRow%d" % (gs, k - 1)
        out["TabSys%sRow%d" % (gs, k)] = module_rows(gs, I, k, ch, prev, rows)
    out.update(split_main(gs, I, module_t(I, len(chunks), len(rch)), "TabSys%sRow%d" % (gs, len(rch) - 1)))
    return out


# The groups of `TabCertQ` with complex pairs (single or double): a `TabSys.MCQTab`, a `CMSys` (D = C, no time
# reversal) and its conjugate by time reversal (R30 step 2). Built after the end of GROUPS_T, in this order.
GROUPS_C = ["C3", "C4", "S4", "C6", "S6", "C3h", "C4h", "T", "C6h", "Th",
            "C1Star", "CiStar", "CsStar", "C2Star", "C3Star", "S4Star", "C2hStar", "C4Star", "D3Star", "C3vStar",
            "C6Star", "S6Star", "C3hStar", "TStar", "D3dStar", "ThStar", "C4hStar", "C6hStar"]


def cplx(v):
    return complex(float(v[0]), float(v[1])) if isinstance(v, list) else complex(float(v))


def unit_entry(z, s):
    """An entry 0, +-1, +-i, times s."""
    for w, out in [(0, {}), (1, {0: s}), (-1, {0: -s}), (1j, {8: s}), (-1j, {8: -s})]:
        if abs(z - w) < 1e-12:
            return out
    raise SystemExit("entry %r is not 0, +-1, +-i" % (z,))


def solve_b(R, S):
    """A unitary monomial matrix b with entries +-1, +-i and b conj(S(g)) = R(g) b for all g, or None."""
    import itertools
    n = len(R[0])
    m = len(S[0])
    if n != m:
        return None
    def good(B):
        for Rg, Sg in zip(R, S):
            for i in range(n):
                for j in range(n):
                    a = sum(B[i][k] * Sg[k][j].conjugate() for k in range(n))
                    b = sum(Rg[i][k] * B[k][j] for k in range(n))
                    if abs(a - b) > 1e-9:
                        return False
        return True
    one = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    if good(one):
        return one
    for perm in itertools.permutations(range(n)):
        for ph in itertools.product([1, -1, 1j, -1j], repeat=n):
            B = [[ph[i] if perm[i] == j else 0 for j in range(n)] for i in range(n)]
            if good(B):
                return B
    return None


def cert_core(gs, tab):
    """What the generator reads from the certificate TabCertQ.<gs>, checked against the table tab."""
    data = read(os.path.join(LEAN, "Tab%sData.lean" % gs))
    rep = read(os.path.join(LEAN, "Tab%sRep.lean" % gs))
    files = cg_files(gs)
    cgtext = "\n".join(read(os.path.join(LEAN, f + ".lean")) for f in files)
    ns = re.search(r"^namespace (\S+)", data, re.M).group(1)
    if ns != "TabCertQ." + gs:
        raise SystemExit("%s: the certificate is in %s, not TabCertQ" % (gs, ns))
    n_el = int(re.search(r"^def mul [(]g h : Fin ([0-9]+)[)]", data, re.M).group(1))
    reps = {}
    for m in re.finditer(r"^def r([0-9]+) [(]g : Fin [0-9]+[)] : MV ([0-9]+) ([0-9]+)", data, re.M):
        reps[int(m.group(1))] = int(m.group(2))
    n = len(reps)
    assert sorted(reps) == list(range(n)), gs
    d = [reps[i] for i in range(n)]
    labels = [i["label"] for i in tab["irreps"]]
    assert len(labels) == n, gs
    dl = re.search(r"Irreps (`0` = .*?); dimensions", " ".join(data.split()))
    cert_labels = re.findall(r"`[0-9]+` = ([^,]+)", dl.group(1))
    if cert_labels != labels:
        raise SystemExit("%s: labels %s in the certificate, %s in the table" % (gs, cert_labels, labels))
    copies = {}
    for m in re.finditer(r"^def c([0-9]+)_([0-9]+)_([0-9]+)(?:_([0-9]+))? :", data, re.M):
        t = tuple(int(a) for a in m.groups()[:3])
        k = 0 if m.group(4) is None else int(m.group(4))
        copies.setdefault(t, []).append((k, m.group(4) is not None))
    mult = {}
    for t, ks in copies.items():
        if [k for k, _ in sorted(ks)] != list(range(len(ks))):
            raise SystemExit("%s: copies of %s are %s" % (gs, t, ks))
        if len(ks) == 1 and ks[0][1]:
            raise SystemExit("%s: one copy of %s with a copy number" % (gs, t))
        mult[t] = len(ks)
    nus = {}
    for t, mt in mult.items():
        for k in range(mt):
            name = ("c%d_%d_%d" % t) if mt == 1 else ("c%d_%d_%d_%d" % (t + (k,)))
            cm = zq_matrix(data, name)
            nu = {}
            for row in cm:
                nu = zq_add(nu, zq_mul(zq_sigma(row[0], 8), row[0]))
            w, nN = norm_witness(nu)
            nus[t + (k,)] = (nu, w, nN)
    access = {}
    for t, mt in mult.items():
        m = re.search(r"^theorem cg_%d_%d_%d :(.*?):=" % t, cgtext, re.M | re.S)
        if not m:
            raise SystemExit("%s: no theorem cg_%d_%d_%d" % ((gs,) + t))
        parts = conjuncts(" ".join(m.group(1).split()))
        name = "cg_%d_%d_%d" % t
        cname = (lambda k: "c%d_%d_%d" % t) if mt == 1 else (lambda k: "c%d_%d_%d_%d" % (t + (k,)))
        acc = []
        for k in range(mt):
            hits = [i for i, q in enumerate(parts) if q.startswith("(" + ALL + " g,") and ("Mof %s " % cname(k)) in q]
            if len(hits) != 1:
                raise SystemExit("%s: copy %d of %s not found once in %s" % (gs, k, t, name))
            acc.append(proj(name, hits[0], len(parts)))
        access[t] = acc
    s = int(re.search(r"scW ([0-9]+) oneW", rep).group(1))
    fl = re.search(r"^theorem faithful : " + ALL + r" g h, (.*?)g = h :=", rep, re.M).group(1)
    faith = [int(a) for a in re.findall(r"Mof [(]r([0-9]+) g[)] = Mof [(]r[0-9]+ h[)] " + TO, fl)]
    assert faith, gs
    for i in range(n):
        assert re.search(r"^theorem rep_%d : " % i, rep, re.M), (gs, i)
    if tab["group"]["order"] != n_el:
        raise SystemExit("%s: order %s in the table, %s in the certificate" % (gs, tab["group"]["order"], n_el))
    return dict(gs=gs, n_el=n_el, n=n, d=d, mult=mult, access=access, nus=nus, s=s, faith=faith, labels=labels,
                files=files)


def table_of(gs):
    name = gs[:-4] + "_double" if gs.endswith("Star") else gs
    with open(os.path.join(ROOT, "tables", "lf", "%s.json" % name), encoding="utf-8") as f:
        return json.load(f)


def info_c(gs):
    tab = table_of(gs)
    I = cert_core(gs, tab)
    labels = I["labels"]
    irs = tab["irreps"]
    if not gs.endswith("Star") and all(i.get("partner") is None for i in irs) and all(i.get("real") for i in irs):
        raise SystemExit("%s: all irreps are real, use the mode of the real groups" % gs)
    if all(i.get("partner") is None for i in irs) and all(i.get("T") is not None for i in irs):
        raise SystemExit("%s: every irrep has a time-reversal matrix, use the mode of the double groups" % gs)
    sg = [labels.index(i["partner"]) if i.get("partner") is not None else x for x, i in enumerate(irs)]
    for x in range(I["n"]):
        assert sg[sg[x]] == x, (gs, x)
    R = [[[[cplx(v) for v in row] for row in m] for m in i["matrices"]] for i in irs]
    B = []
    for x, i in enumerate(irs):
        if sg[x] == x and i.get("T") is not None:
            b = [[cplx(v) for v in row] for row in i["T"]]
        else:
            b = solve_b(R[x], R[sg[x]])
            if b is None:
                raise SystemExit("%s: no time-reversal matrix for %s" % (gs, labels[x]))
        B.append([[unit_entry(complex(v), I["s"]) for v in row] for row in b])
    I.update(sg=sg, B=B, src=("T" if gs.endswith("Star") else "single"))
    return I


def prev_c(gs):
    i = GROUPS_C.index(gs)
    return "TabSys%s" % (GROUPS_T[-1] + "Star" if i == 0 else GROUPS_C[i - 1])


def module_c_tab(I):
    gs = I["gs"]
    n, d, mult, N = I["n"], I["d"], I["mult"], I["n_el"]
    jname = (gs[:-4] + "_double") if gs.endswith("Star") else gs
    L = []
    w = L.append
    w("import LeanFS.TabSysCxQ")
    w("import LeanFS.Tab%sData" % gs)
    w("import LeanFS.%s" % prev_c(gs))
    w("")
    w("/-!")
    w("# The table `%s.json` as a `TabSys.MCQTab`: the data (hexpr R30, step 2)" % jname)
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The names of the certificate `Tab%sData` put together as an `MCQTab`," % gs)
    w("with the pairing of the conjugate irreps, the time-reversal matrices (times the scale), the norms of the copies")
    w("and the witnesses that they are not zero. The checks are in `TabSys%sBurn<k>` (Burnside, row by row) and" % gs)
    w("`TabSys%s`." % gs)
    w("(It imports `%s` only so that the heavy modules are built one after another.)" % prev_c(gs))
    w("-/")
    w("")
    w("namespace TabSys.%s" % gs)
    w("")
    w("open TabCertQ TabCertQ.%s" % gs)
    w("")
    w("/-- The dimensions of %s. -/" % ", ".join(I["labels"]))
    w("def d : Fin %d %s %s := ![%s]" % (n, TO, NAT, ", ".join(str(x) for x in d)))
    w("")
    w("/-- The irreps, times `%d`. -/" % I["s"])
    w("def r : %s x : Fin %d, Fin %d %s MV (d x) (d x)" % (ALL, n, N, TO))
    for i in range(n):
        w("  | %s%d, _%s => r%d" % (LA, i, RA, i))
    w("  | %s_ + %d, h%s => absurd h (by omega)" % (LA, n, RA))
    w("")
    w("/-- The conjugate irreps. -/")
    w("def sg : Fin %d %s Fin %d := ![%s]" % (n, TO, n, ", ".join(str(x) for x in I["sg"])))
    w("")
    for x in range(n):
        w("/-- Time reversal from %s to %s, times `%d`. -/" % (I["labels"][I["sg"][x]], I["labels"][x], I["s"]))
        w("def b%d : MV %d %d := ![%s]" % (x, d[x], d[I["sg"][x]], ", ".join(
            "![%s]" % ", ".join(zq_lean(v) for v in row) for row in I["B"][x])))
        w("")
    w("/-- The time-reversal matrices, times `%d`. -/" % I["s"])
    w("def b : %s x : Fin %d, MV (d x) (d (sg x))" % (ALL, n))
    for i in range(n):
        w("  | %s%d, _%s => b%d" % (LA, i, RA, i))
    w("  | %s_ + %d, h%s => absurd h (by omega)" % (LA, n, RA))
    w("")
    w("/-- The number of copies of `z` in `x %s y`. -/" % OTIMES)
    w("def mT : List ((%s %s %s %s %s) %s %s) :=" % (NAT, TIMES, NAT, TIMES, NAT, TIMES, NAT))
    w("  [%s]" % ", ".join("((%d, %d, %d), %d)" % (t + (mult[t],)) for t in sorted(mult)))
    w("")
    w("def m (x y z : Fin %d) : %s := (mT.lookup (x.val, y.val, z.val)).getD 0" % (n, NAT))
    w("")
    w("/-- The copies, times `%d`; zero off the channels. -/" % I["s"])
    w("def c : %s x y z : Fin %d, %s %s MV (d x * d y) (d z)" % (ALL, n, NAT, TO))
    for t in sorted(mult):
        if mult[t] == 1:
            w("  | %d, %d, %d, 0 => c%d_%d_%d" % (t + t))
        else:
            for k in range(mult[t]):
                w("  | %d, %d, %d, %d => c%d_%d_%d_%d" % (t + (k,) + t + (k,)))
    w("  | _, _, _, _ => fun _ _ => V.z")
    w("")
    for fld, doc, ty, idx in [("nu", "The norms of the copies, times `%d`: `c_k^H c_k = nu k`." % (I["s"] ** 2), "V", 0),
                              ("nw", "Witnesses: `nu k * nw k = nN k`, the product of the conjugates of `nu k`.", "V", 1),
                              ("nN", "The integers `nu k * nw k`.", chr(0x2124), 2)]:
        w("/-- %s -/" % doc)
        w("def %s : Fin %d %s Fin %d %s Fin %d %s %s %s %s" % (fld, n, TO, n, TO, n, TO, NAT, TO, ty))
        for key in sorted(I["nus"]):
            v = I["nus"][key][idx]
            w("  | %d, %d, %d, %d => %s" % (key + ((zq_lean(v) if idx < 2 else "(%d)" % v),)))
        w("  | _, _, _, _ => %s" % ("V.z" if idx < 2 else "0"))
        w("")
    w("/-- The inverses. -/")
    w("def inv (g : Fin %d) : Fin %d := (List.finRange %d).find? (fun h => mul h g = gE) |>.getD gE" % (N, N, N))
    w("")
    w("/-- **The table `%s` with time reversal.** -/" % jname)
    w("def table : MCQTab where")
    for k, v in [("N", N), ("mul", "mul"), ("e", "gE"), ("inv", "inv"), ("n", n), ("d", "d"), ("s", I["s"]),
                 ("r", "r"), ("m", "m"), ("c", "c"), ("nu", "nu"), ("nw", "nw"), ("nN", "nN"), (chr(0x3c3), "sg"),
                 ("b", "b")]:
        w("  %s := %s" % (k, v))
    w("")
    w("end TabSys.%s" % gs)
    return "\n".join(L) + "\n"


def module_c(I, nburn, nrow):
    gs = I["gs"]
    n, d, mult = I["n"], I["d"], I["mult"]
    jname = (gs[:-4] + "_double") if gs.endswith("Star") else gs
    L = []
    w = L.append
    w("import LeanFS.TabSys%sRow%d" % (gs, nrow - 1))
    w("import LeanFS.%s" % I["files"][-1])
    w("")
    w("/-!")
    w("# The table `%s.json` with complex irreps is a complex system of couplings (hexpr R30, step 2)" % jname)
    w("")
    w("Written by `tools/gen_lean_tabsys.py`. The certificates `Tab%sRep` (the homomorphism, a faithful family of" % gs)
    w("irreps), the theorems `cg_<x>_<y>_<z>` (one conjunct per copy) and the checks of `TabSysCxQ`, run by the kernel")
    w("here and in `TabSys%sBurn<k>`, `TabSys%sRow<k>` on the data `TabSys%sTab`, make the table a `TabSys.MCQTab` with"
      % (gs, gs, gs))
    w("all its facts;")
    w("so `CMTable.cmsys` gives a `CMSys` (`D = %s`, without time reversal) whose channels are the irreps %s, and"
      % (chr(0x2102), ", ".join(I["labels"])))
    w("whose couplings are the matrices of the table; `CTTable.cmsysT` is its conjugate by time reversal (`TimeConj`).")
    w("")
    w("* `facts` : what the certificates and the checks prove;")
    w("* **`cmsys`** : the `CMSys` of the table; **`cmsysT`** : its conjugate by time reversal.")
    w("-/")
    w("")
    w("namespace TabSys.%s" % gs)
    w("")
    w("open TabCertQ TabCertQ.%s" % gs)
    w("")
    checks = [("one", "oneCheck"), ("inv", "invCheck"), ("id", "idCheck"), ("chi", "chiCheckQ"),
              (chr(0x3c3) * 2, "\u03c3Check"), ("bUnit", "bUnitCheck")]
    for a, b in checks:
        w("set_option maxHeartbeats 0 in")
        w("theorem %s_ok : table.%s = true := by decide +kernel" % (a, b))
    w("")
    rows_assembly(w, I, "bc", "bCheck", "table.b_of_rows", "bc")
    rows_assembly(w, I, "iso", "isoCheck", "MQTab.iso_of_rows (Q := table.toMQTab)", "iso")
    rows_assembly(w, I, "nu", "nuCheck", "MQTab.nu_of_rows (Q := table.toMQTab)", "nu")
    rows_assembly(w, I, "dim", "dimCheck", "MQTab.dim_of_rows (Q := table.toMQTab)", "dim")
    checks = checks + [("bc", ""), ("iso", ""), ("nu", ""), ("dim", "")]
    for x in range(n):
        w("theorem burnR%d : %s i, table.burnRow %s%d, by decide%s i = true := by" % (x, ALL, LA, x, RA))
        w("  intro i")
        w("  change Fin %d at i" % d[x])
        w("  fin_cases i")
        w("  exacts [%s]" % ", ".join("burn_%d_%d" % (x, i) for i in range(d[x])))
        w("")
    w("/-- Burnside, from the rows. -/")
    w("theorem burn_ok : table.burnCheck = true := by")
    w("  refine allF_of_forall fun x => ?_")
    w("  change Fin %d at x" % n)
    w("  fin_cases x")
    w("  exacts [%s]" % ", ".join("allF_of_forall burnR%d" % x for x in range(n)))
    w("")
    seq = " <;> " if n > 1 else "; "
    for x in range(n):
        fx = "%s%d, by decide%s" % (LA, x, RA)
        w("/-- The copies of `%s %s y` intertwine (`cg_%d_<y>_<z>` of the certificate). -/" % (I["labels"][x], OTIMES, x))
        w("theorem cg%d : %s y z (k : Fin (table.m %s y z)) g," % (x, ALL, fx))
        w("    QTab.CGP (Mof (table.r %s g)) (Mof (table.r y g)) (Mof (table.c %s y z k))" % (fx, fx))
        w("      (Mof (table.r z g)) table.s := by")
        w("  intro y z")
        w("  change Fin %d at y; change Fin %d at z" % (n, n))
        w("  fin_cases y%sfin_cases z" % seq)
        for y in range(n):
            for z in range(n):
                t = (x, y, z)
                mt = mult.get(t, 0)
                if mt == 0:
                    w("  · intro k; exact Fin.elim0 k")
                    continue
                w("  · intro k g")
                w("    rcases k with %s%s, hk%s" % (LA, " | ".join(["_"] * mt + ["k"]), RA))
                for acc in I["access"][t]:
                    w("    · have hc := QTab.CGP.mk (%s g); exact hc" % acc)
                w("    · change _ < %d at hk; omega" % mt)
        w("")
    w("/-- **What the certificates and the checks prove.** -/")
    w("theorem facts : table.Facts where")
    w("  s_ne := by decide")
    w("  hom x g h := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g h).1" % i for i in range(n)))
    w("  faith g h hx := faithful g h %s" % " ".join("(hx (%d : Fin %d))" % (i, n) for i in I["faith"]))
    w("  unit x g := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("(rep_%d g g).2" % i for i in range(n)))
    w("  cg x y z := by")
    w("    change Fin %d at x" % n)
    w("    fin_cases x")
    w("    exacts [%s]" % ", ".join("cg%d y z" % i for i in range(n)))
    for a, _ in checks + [("burn", "")]:
        w("  %s := %s_ok" % (a, a))
    w("")
    w("/-- **The `CMSys` of `%s`** (`D = %s`, without time reversal): the complex recoupling numbers and the 9-%s"
      % (jname, chr(0x2102), chr(0x393)))
    w("(`CNine`) hold for it. -/")
    w("noncomputable def cmsys := MCQTab.cmsys facts")
    w("")
    w("/-- **Its conjugate by time reversal** (`TimeConj`): the numbers at `x, y, %s` are the complex conjugates of those"
      % chr(0x2026))
    w("of `cmsys` at the conjugate irreps. -/")
    w("noncomputable def cmsysT := MCQTab.cmsysT facts")
    w("")
    w("end TabSys.%s" % gs)
    return "\n".join(L) + "\n"


def modules_c(gs):
    """The modules of a group with complex irreps: name -> text."""
    I = info_c(gs)
    chunks = burn_chunks(I)
    out = {"TabSys%sTab" % gs: module_c_tab(I)}
    for k, ch in enumerate(chunks):
        out["TabSys%sBurn%d" % (gs, k)] = module_m_burn(gs, I, k, ch)
    rch = row_chunks(I)
    rows = [("bc", "bRow"), ("iso", "isoRow"), ("nu", "nuRow"), ("dim", "dimRow")]
    for k, ch in enumerate(rch):
        prev = "TabSys%sBurn%d" % (gs, len(chunks) - 1) if k == 0 else "TabSys%sRow%d" % (gs, k - 1)
        out["TabSys%sRow%d" % (gs, k)] = module_rows(gs, I, k, ch, prev, rows)
    out.update(split_main(gs, I, module_c(I, len(chunks), len(rch)), "TabSys%sRow%d" % (gs, len(rch) - 1)))
    return out


def main(argv):
    for g in (argv or GROUPS + GROUPS_M + [x + "Star" for x in GROUPS_T] + GROUPS_C):
        if g in GROUPS_C:
            for name, text in modules_c(g).items():
                p = os.path.join(LEAN, name + ".lean")
                with open(p, "w", encoding="utf-8", newline="\n") as f:
                    f.write(text)
                print("wrote", os.path.relpath(p, ROOT))
            continue
        if g.endswith("Star") and g[:-4] in GROUPS_T:
            for name, text in modules_t(g[:-4]).items():
                p = os.path.join(LEAN, name + ".lean")
                with open(p, "w", encoding="utf-8", newline="\n") as f:
                    f.write(text)
                print("wrote", os.path.relpath(p, ROOT))
            continue
        if g in GROUPS_M:
            for name, text in modules_m(g).items():
                p = os.path.join(LEAN, name + ".lean")
                with open(p, "w", encoding="utf-8", newline="\n") as f:
                    f.write(text)
                print("wrote", os.path.relpath(p, ROOT))
            continue
        p = os.path.join(LEAN, "TabSys%s.lean" % g)
        text = module(g)
        with open(p, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        print("wrote", os.path.relpath(p, ROOT))


if __name__ == "__main__":
    main(sys.argv[1:])
