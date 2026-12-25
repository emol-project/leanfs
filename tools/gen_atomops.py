#!/usr/bin/env python3
"""One- and two-body reduced elements in the atomic shells d^n, f^n, (3/2)^n, (5/2)^n, (7/2)^n from the tables of cfp, in
exact arithmetic (tools/atom.py): tables/lf/atomops_<shell>.json, kind "atomops". Standard library only.

  "U<k>"      <x||U^k||y>, U^k = sum_i u^k(i), <l||u^k||l> = 1 (j shells: <j||u^k||j> = 1); k = 1 .. 2l, 1 .. 2j
  "V1<k>"     <x||V^(1k)||y>, V^(1k) = sum_i s(i) u^k(i), <s||s||s> = sqrt(3/2) (l shells; "V11" of Nielson and Koster);
              odd k only for f, all k for d
  "P<kappa><k>", "P<J>"   <x||(a+ (x) a+)^(kappa k)||y>, x with n, y with n - 2 electrons; the first a+ coupled first
  "F<k>"      (l shells) the coefficient of Slater's integral F^k in the Coulomb energy, between terms with the same S, L
Rows [n, x, y, value, signed square], x and y the numbers in "states" (those of the table of cfp); x <= y for U, V, F:
  <y||U^k||x> = (-1)^(Lx - Ly) <x||U^k||y>, <y||V^(1k)||x> = (-1)^(Lx - Ly + Sx - Sy) <x||V^(1k)||y>, F symmetric.
The states are those of the cfp, the new electron first: see tools/atom.py for the signs of Nielson and Koster.
Elements that are not listed are zero. The Coulomb operator of a pair: sum_k F^k f_k; with the pairs: its matrix element
between x and x' is (1/2) sum over (kappa k), y of <x||P||y><x'||P||y> E(kappa k) / ([S][L]), E the energy of the pair term.
Usage: python tools/gen_atomops.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import lftab as L  # noqa: E402
from atom import Shell, val  # noqa: E402

TAB = os.path.join(ROOT, "tables", "lf")


def make(name, nmax):
    sh = Shell(os.path.join(TAB, f"cfp_{name}.json"))
    l2 = sh.l2
    ops = {}
    for k in range(1, l2 + 1):
        ops[f"U{k}"] = ("one", lambda n, x, y, k=k: sh.U(n, k, x, y))
    if not sh.jj:
        for k in range(1, l2 + 1):
            if name == "d" or k % 2:
                ops[f"V1{k}"] = ("one", lambda n, x, y, k=k: sh.V(n, k, x, y))
        for k in range(0, l2 + 1):
            ops[f"P{(k + 1) % 2 ^ 1}{k}"] = ("pair", lambda n, x, y, k=k: sh.pair(n, x, y, (k % 2, k)))
        for k in range(2, l2 + 1, 2):
            ops[f"F{k}"] = ("one", lambda n, x, y, k=k: sh.slater(n, k, x, y))
    else:
        for k in range(0, l2, 2):
            ops[f"P{k}"] = ("pair", lambda n, x, y, k=k: sh.pair(n, x, y, (k,)))
    out = {}
    for o, (kind, f) in ops.items():
        rows = []
        for n in range(1 if kind == "one" else 2, nmax + 1):
            X = sh.states[n]
            Y = X if kind == "one" else sh.states[n - 2]
            for i, x in enumerate(X):
                for j, y in enumerate(Y):
                    if kind == "one" and j < i:
                        continue
                    s = f(n, x, y)
                    if s:
                        rows.append([n, i, j, val(s), str(s)])
        out[o] = rows
    t = {"format": L.FORMAT, "kind": "atomops", "name": sh.t["name"], "convention": __doc__.split("Usage:")[0].strip(),
         "generator": "tools/gen_atomops.py", "lean": ["oneBody_any", "wigner_eckart_left", "PairOps.prodOps"],
         "shell": sh.t["shell"], "labels": sh.t["labels"], "cfp": f"cfp_{name}.json",
         "states": {str(n): [list(x) for x in sh.states[n]] for n in range(nmax + 1)}, "operators": out}
    p = os.path.join(TAB, f"atomops_{name}.json")
    L.dump(t, p)
    print(name, {o: len(r) for o, r in out.items()}, os.path.getsize(p) // 1024, "kB", flush=True)


if __name__ == "__main__":
    for nm, nm2 in (("j3_2", 4), ("j5_2", 6), ("j7_2", 8), ("d", 5), ("f", 7)):
        make(nm, nm2)
