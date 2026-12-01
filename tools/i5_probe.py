"""I5 probe: values of the invariant forms (transvectants) on the bases of the channels of I*, used to show in
`LeanFS/IStarHole.lean` that the forms are nonzero."""
from fractions import Fraction as F
def mono(n,k): return {(n-k,k):F(1)}
def lin(*t):
    r={}
    for c,p in t:
        for k,v in p.items(): r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
def trv(r,f,v):
    P={}
    for (a,b),c in v.items():
        for (e,g),h in f.items(): P[(a,b,e,g)]=P.get((a,b,e,g),0)+c*h
    for _ in range(r):
        Q={}
        for (a,b,e,g),c in P.items():
            if a and g: Q[(a-1,b,e,g-1)]=Q.get((a-1,b,e,g-1),0)+c*a*g
            if b and e: Q[(a,b-1,e-1,g)]=Q.get((a,b-1,e-1,g),0)-c*b*e
        P={k:v for k,v in Q.items() if v}
    return sum(P.values())
E={'T2':[mono(6,3),lin((3,mono(6,1)),(-1,mono(6,6))),lin((1,mono(6,0)),(3,mono(6,5)))],
 'G':[mono(6,2),mono(6,4),lin((2,mono(6,1)),(1,mono(6,6))),lin((1,mono(6,0)),(-2,mono(6,5)))],
 'E2':[lin((1,mono(7,0)),(-7,mono(7,5))),lin((7,mono(7,2)),(1,mono(7,7)))]}
for X,r in [('T2',6),('G',6),('E2',7)]:
    for i in range(len(E[X])):
        for j in range(len(E[X])):
            v=trv(r,E[X][j],E[X][i])
            if v: print(X,"u=e",i,"w=e",j,v)
for n in range(6):
    print("spin",n,trv(n,mono(n,n),mono(n,0)))
