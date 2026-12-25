#!/usr/bin/env python3
"""The kernel certificates of the cfp of (3/2)^n, (5/2)^n, (7/2)^n (LeanFS/TabShellJ.lean, TabShJ32.lean, TabShJ52.lean,
TabShJ72.lean written by tools/gen_lean_cfpj.py), standard library only.

 1. the Lean modules are exactly what the generator writes now from tables/lf/cfp_j*_2.json, all imported by
    LeanFSTables.lean;
 2. independently of the table: the integers of the modules (elements of the creation operators between the states J-^k |v J J>)
    satisfy the anticommutation relations on 60 random pairs of orbitals and states for each shell, and the states are as
    many as the determinants;
 3. control: the module written from a table with one sign changed is another one (the sign is in `R`, which `top_<n>` compares
    with the integers in the kernel).
Last line: FAILURES n.
"""
import json
import math
import os
import random
import sys
import tempfile
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import gen_lean_cfpj as G  # noqa: E402

FAIL = []


def report(label, ok, detail=""):
    print(("ok   " if ok else "FAIL ") + label + (": " + detail if detail else ""))
    if not ok:
        FAIL.append(label)


def read(p):
    with open(p, encoding="utf-8") as fh:
        return fh.read()


imported = set(read(os.path.join(ROOT, "LeanFSTables.lean")).split("\n"))
text = {}
for e in (3, 5, 7):
    mod, s = G.make(e)
    text[e] = s
    report(f"{mod} is that of the generator and imported", read(os.path.join(ROOT, "LeanFS", mod + ".lean")) == s and
           f"import LeanFS.{mod}" in imported, f"{s.count(chr(10))} lines")

rng = random.Random(5)
for e in (3, 5, 7):
    sh, S = G.data(e)
    m = sh.m
    cnt = [len(x) for x in S]
    ok = cnt == [math.comb(m, n) for n in range(m + 1)]

    def el(n, u, c, p):                        # <c|a+_u|p> between normalized states, times the norms
        return Fr(sh.dot(S[n + 1][c][2], G.cre(u, S[n][p][2])))

    def M(n, p):
        return S[n][p][0][1] - 2 * S[n][p][1]
    dev = full = 0
    for _ in range(60):
        n = rng.randrange(1, m)
        u, v = rng.randrange(m), rng.randrange(m)
        p, q = rng.randrange(cnt[n]), rng.randrange(cnt[n])
        if rng.random() < 0.8:                 # states whose M agree, so that the sums are not empty
            q = rng.choice([q for q in range(cnt[n]) if M(n, q) + 2 * (u - v) == M(n, p)] or [q])
        # <p| a_u a+_v + a+_v a_u |q> = delta |p>|q> norm, with the dual orbitals (norm B_u)
        s = sum(el(n, u, c, p) * el(n, v, c, q) / S[n + 1][c][3] for c in range(cnt[n + 1]))
        s += sum(el(n - 1, v, p, d) * el(n - 1, u, q, d) / S[n - 1][d][3] for d in range(cnt[n - 1]))
        full += bool(s) or any(el(n, u, c, p) for c in range(cnt[n + 1]))
        nu = sh.dot(G.cre(u, S[0][0][2]), G.cre(u, S[0][0][2]))
        dev += s != (nu * S[n][p][3] if u == v and p == q else 0)
    report(f"j = {e}/2: dimensions and 60 anticommutators, exact", ok and not dev, f"{cnt}, {dev} wrong, {full} with terms")

with tempfile.TemporaryDirectory() as tmp:     # a table with one sign changed
    os.makedirs(os.path.join(tmp, "tables", "lf"))
    with open(os.path.join(ROOT, "tables", "lf", "cfp_j5_2.json"), encoding="utf-8") as fh:
        t = json.load(fh)
    c = t["cfp"][7]
    c["value_ssq"] = str(-Fr(c["value_ssq"]))
    with open(os.path.join(tmp, "tables", "lf", "cfp_j5_2.json"), "w", encoding="utf-8") as fh:
        json.dump(t, fh)
    keep, G.ROOT = G.ROOT, tmp
    report("control: a sign changed gives another module", G.make(5)[1] != text[5])
    G.ROOT = keep

print("FAILURES", len(FAIL))
sys.exit(1 if FAIL else 0)
