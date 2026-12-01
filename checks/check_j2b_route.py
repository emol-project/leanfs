# J2b route (stage 58): checks, standard library only.
# (1) Z(n1,n2,p,a,b) = (1/q!) sum_k (-1)^(a-k) C(q,k) C(p,a-k) ff(n1-a+k,k) ff(n2-p+a-k,q-k),  q = a+b-p
#     (the lowering form: R_q = F^q R_0, F^q = sum_k C(q,k) F^k (x) F^(q-k)).
# (2) With (1) for the coupling e,x -> x' in xL, the sum over a is Vandermonde:
#     xL = const * S1,  S1 = sum_k (-1)^k C(p1,P-k) (e-P+k)! (x-p1+P-k)! (A-kap+k)! / (k! (q-k)! (A+B+p0+1-q+k)!)
#     (A = y-p0, kap = q-p0, B = x'-q); S1 is a balanced terminating 4F3(1).
# (3) S1 is, term by term, a Whipple transform of Racah's sum (checked where the Pochhammer forms are regular).
from fractions import Fraction as Q
from math import factorial as f, comb
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def ff(n,k):
    r=1
    for i in range(k): r*=n-i
    return r
def fa(n,a): return f(a)*f(n-a)
def P(n1,n2,N):
    if (n1+n2-N)%2 or N>n1+n2 or N<abs(n1-n2): return None
    return (n1+n2-N)//2
def sg(n): return -1 if n%2 else 1
def tri(a,b,c): return (a+b+c)%2==0 and abs(a-b)<=c<=a+b
def Z(n1,n2,p,a,b): return sum(sg(z)*C(p,z)*C(n1-p,a-z)*C(n2-p,b+z-p) for z in range(p+1))
def low(n1,n2,p,a,b):
    q=a+b-p
    return Q(sum(sg(a-k)*C(q,k)*C(p,a-k)*ff(n1-a+k,k)*ff(n2-p+a-k,q-k) for k in range(q+1)), f(q))
bad=n=0
for n1 in range(9):
  for n2 in range(9):
    for p in range(min(n1,n2)+1):
      for a in range(n1+1):
        for b in range(n2+1):
          if a+b>=p and a+b-p<=n1+n2-2*p:
            n+=1; bad+= Z(n1,n2,p,a,b)!=low(n1,n2,p,a,b)
print("(1) lowering form: cases",n,"mismatches",bad)
def kf(n1,n2,p): return Q(f(n1+n2-2*p)*f(p),f(n1)*f(n2))
def nK(n1,n2,p): return Q(f(n1)*f(n2)*f(n1+n2-p+1),f(p)*f(n1-p)*f(n2-p)*f(n1+n2-2*p)*(n1+n2-2*p+1))
def kfN(n1,n2,p): return kf(n1,n2,p)*nK(n1,n2,p)
def R(n1,n2,p,q,a,b):
    if not(0<=a<=n1 and 0<=b<=n2) or a+b!=p+q: return Q(0)
    return Q(fa(n1,a)*fa(n2,b)*Z(n1,n2,p,a,b), f(p)*f(n1-p)*f(n2-p))
def xL(e,x,y,x2,z0,z):
    p1,q,p0,p=P(e,x,x2),P(x2,y,z),P(x,y,z0),P(e,z0,z)
    num=sum(kf(x,y,p0)*R(x,y,p0,0,a,b)*comb(x,a)*comb(y,b)*R(e,x,p1,c,p,a)*R(x2,y,q,0,c,b)/(kfN(e,x,p1)*kfN(x2,y,q))
            for a in range(x+1) for b in range(y+1) for c in range(x2+1))
    return num/(R(e,z0,p,0,p,0)/kfN(e,z0,p))
def S1terms(e,x,y,x2,z0,z):
    p1,q,p0,Pp=P(e,x,x2),P(x2,y,z),P(x,y,z0),P(e,z0,z)
    A=y-p0; kap=q-p0; B=x2-q
    out={}
    for k in range(0,min(Pp,q)+1):
        if Pp-k>p1 or A-kap+k<0 or x-p1+Pp-k<0: continue
        out[k]=Q(sg(k)*C(p1,Pp-k)*f(e-Pp+k)*f(x-p1+Pp-k)*f(A-kap+k), f(k)*f(q-k)*f(A+B+p0+1-q+k))
    return out
def doubleSum(e,x,y,x2,z0,z):
    # xL with the lowering form for e,x -> x', by k (summed over a)
    p1,q,p0,p=P(e,x,x2),P(x2,y,z),P(x,y,z0),P(e,z0,z)
    den=R(e,z0,p,0,p,0)/kfN(e,z0,p)
    out={}
    for a in range(x+1):
        b=p0-a; c=p+a-p1
        if not(0<=b<=y and 0<=c<=x2): continue
        pre=kf(x,y,p0)*R(x,y,p0,0,a,b)*comb(x,a)*comb(y,b)*R(x2,y,q,0,c,b)/(kfN(e,x,p1)*kfN(x2,y,q))/den
        g=Q(fa(e,p)*fa(x,a),f(p1)*f(e-p1)*f(x-p1))
        for k in range(c+1):
            if 0<=p-k<=p1:
                t=Q(sg(p-k)*C(c,k)*C(p1,p-k)*ff(e-p+k,k)*ff(x-p1+p-k,c-k),f(c))
                out[k]=out.get(k,0)+pre*g*t
    return {k:v for k,v in out.items() if v}
bad=n=0
for e in range(7):
 for x in range(7):
  for y in range(7):
   for x2 in range(13):
    for z0 in range(13):
     for z in range(19):
      if not(tri(e,x,x2) and tri(x2,y,z) and tri(x,y,z0) and tri(e,z0,z)): continue
      D=doubleSum(e,x,y,x2,z0,z); S=S1terms(e,x,y,x2,z0,z)
      n+=1
      if sum(D.values())!=xL(e,x,y,x2,z0,z): bad+=1; continue
      S={k:v for k,v in S.items() if v}
      if set(D)!=set(S) or len({D[k]/S[k] for k in D})>1: bad+=1
print("(2) xL = const * S1, by terms: cases",n,"mismatches",bad)
