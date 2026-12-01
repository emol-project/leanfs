"""I4 probe: decompositions of G' (x) X and I' (x) X for the nine channels of I*, from characters."""
from math import sin, pi

cls = [(0, 1), (pi, 1), (pi / 5, 12), (2 * pi / 5, 12), (3 * pi / 5, 12), (4 * pi / 5, 12), (pi / 3, 20),
       (2 * pi / 3, 20), (pi / 2, 30)]


def spin(n):
    return [n + 1 if a == 0 else ((-1) ** n * (n + 1) if abs(a - pi) < 1e-12 else sin((n + 1) * a) / sin(a))
            for a, _ in cls]


def sub(u, v):
    return [a - b for a, b in zip(u, v)]


ch = {'A': spin(0), "E1'": spin(1), 'T1': spin(2), "G'": spin(3), 'H': spin(4), "I'": spin(5)}
ch['G'] = sub(spin(8), ch['H'])
ch['T2'] = sub(spin(6), ch['G'])
ch["E2'"] = sub(spin(7), ch["I'"])


def ip(u, v):
    return sum(a * b * w for a, b, (_, w) in zip(u, v, cls)) / 120


for k, v in ch.items():
    assert abs(ip(v, v) - 1) < 1e-9, k
for x in ["G'", "I'"]:
    for y in ch:
        prod = [a * b for a, b in zip(ch[x], ch[y])]
        dec = {k: round(ip(prod, v)) for k, v in ch.items() if round(ip(prod, v))}
        mx = max(dec.values())
        print(f"{x} x {y} ({round(prod[0])}): {dec}" + ("  MULT" if mx > 1 else ""))
