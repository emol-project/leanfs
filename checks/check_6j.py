# X_L, X_R of the Lean couplings (unnormalized, Racah's vectors) against the 6j symbol.
from fractions import Fraction as Q
from math import factorial as f, comb, sqrt
def rs(n1,n2,p,a,b):
    return sum(Q((-1)**z, f(z)*f(p-z)*f(a-z)*f(n2-b-z)*f(n1+z-p-a)*f(b+z-p))
               for z in range(p+1) if z<=a and z+b<=n2 and p+a<=n1+z and p<=b+z)
def R(n1,n2,p,q,a,b):
    if not(0<=a<=n1 and 0<=b<=n2) or a+b!=p+q: return Q(0)
    return f(a)*f(n1-a)*f(b)*f(n2-b)*rs(n1,n2,p,a,b)
def kf(n1,n2,p): return Q(f(n1+n2-2*p)*f(p),f(n1)*f(n2))
def nK(n1,n2,p): return Q(f(n1)*f(n2)*f(n1+n2-p+1),f(p)*f(n1-p)*f(n2-p)*f(n1+n2-2*p)*(n1+n2-2*p+1))
def kfN(n1,n2,p): return kf(n1,n2,p)*nK(n1,n2,p)
def P(n1,n2,N):  # label
    if (n1+n2-N)%2 or N>n1+n2 or N<abs(n1-n2): return None
    return (n1+n2-N)//2
def xL(e,x,y,x2,z0,z):
    p1,q,p0,p=P(e,x,x2),P(x2,y,z),P(x,y,z0),P(e,z0,z)
    num=sum(kf(x,y,p0)*R(x,y,p0,0,a,b)*comb(x,a)*comb(y,b)*R(e,x,p1,c,p,a)*R(x2,y,q,0,c,b)/(kfN(e,x,p1)*kfN(x2,y,q))
            for a in range(x+1) for b in range(y+1) for c in range(x2+1))
    return num/(R(e,z0,p,0,p,0)/kfN(e,z0,p))
def xR(e,x,y,y2,z0,z):
    # e,y -> y2 ; x,y2 -> z ; against x,y->z0 ; e,z0->z.  numerator: a_q(x (x) a_{p1}(v (x) .))(b_{p0} u)
    p1,q,p0,p=P(e,y,y2),P(x,y2,z),P(x,y,z0),P(e,z0,z)
    num=sum(kf(x,y,p0)*R(x,y,p0,0,a,b)*comb(x,a)*comb(y,b)*R(e,y,p1,c,p,b)*R(x,y2,q,0,a,c)/(kfN(e,y,p1)*kfN(x,y2,q))
            for a in range(x+1) for b in range(y+1) for c in range(y2+1))
    return num/(R(e,z0,p,0,p,0)/kfN(e,z0,p))
def tri(a,b,c): return (a+b+c)%2==0 and abs(a-b)<=c<=a+b
def D(a,b,c): return f((a+b-c)//2)*f((a-b+c)//2)*f((-a+b+c)//2)/f((a+b+c)//2+1)
def sixj(a,b,c,d,e_,g):  # {a b c; d e g}, doubled; Racah's formula
    t=[(a+b+c)//2,(a+e_+g)//2,(d+b+g)//2,(d+e_+c)//2]; u=[(a+b+d+e_)//2,(a+c+d+g)//2,(b+c+e_+g)//2]
    s=sum(Q((-1)**k*f(k+1), f(k-t[0])*f(k-t[1])*f(k-t[2])*f(k-t[3])*f(u[0]-k)*f(u[1]-k)*f(u[2]-k))
          for k in range(max(t),min(u)+1))
    return float(s)*sqrt(D(a,b,c)*D(a,e_,g)*D(d,b,g)*D(d,e_,c))
mu=lambda n1,n2,N: sqrt(float(kf(n1,n2,P(n1,n2,N))**2*nK(n1,n2,P(n1,n2,N))))
cnt=bad=0
for e in (1,3):
 for x in range(5):
  for y in range(5):
   for x2 in range(9):
    for z0 in range(9):
     for z in range(13):
      if not(tri(e,x,x2) and tri(x2,y,z) and tri(x,y,z0) and tri(e,z0,z)): continue
      # X_CG = (-1)^{(e+x+y+z)/2} sqrt((x2+1)(z0+1)) {e x x2; y z z0}
      XCG=(-1)**((e+x+y+z)//2)*sqrt((x2+1)*(z0+1))*sixj(e,x,x2,y,z,z0)
      pred=XCG*mu(x,y,z0)*mu(e,z0,z)/(mu(x2,y,z)*mu(e,x,x2))
      cnt+=1; bad+=abs(float(xL(e,x,y,x2,z0,z))-pred)>1e-9
print("X_L: cases",cnt,"bad",bad)
cnt=bad=0
for e in (1,3):
 for x in range(5):
  for y in range(5):
   for y2 in range(9):
    for z0 in range(9):
     for z in range(13):
      if not(tri(e,y,y2) and tri(x,y2,z) and tri(x,y,z0) and tri(e,z0,z)): continue
      # X_CG = (-1)^{(e+x+y2+z0)/2} sqrt((y2+1)(z0+1)) {e y y2; x z z0}
      XCG=(-1)**((e+x+y2+z0)//2)*sqrt((y2+1)*(z0+1))*sixj(e,y,y2,x,z,z0)
      pred=XCG*mu(x,y,z0)*mu(e,z0,z)/(mu(x,y2,z)*mu(e,y,y2))
      cnt+=1; bad+=abs(float(xR(e,x,y,y2,z0,z))-pred)>1e-9
print("X_R: cases",cnt,"bad",bad)

def wV(e1,e2,pi,z0,z1,z):
    l,p1,p,q=P(e1,e2,pi),P(e2,z0,z1),P(e1,z1,z),P(pi,z0,z)
    num=sum(kf(e1,e2,l)/comb(pi,q)*R(e1,e2,l,q,a,b)*comb(e1,a)*comb(e2,b)*R(e2,z0,p1,c,b,0)/kfN(e2,z0,p1)*R(e1,z1,p,0,a,c)/kfN(e1,z1,p)
            for a in range(e1+1) for b in range(e2+1) for c in range(z1+1))
    return num/(R(pi,z0,q,0,q,0)/kfN(pi,z0,q))
import itertools
data=[]
for e1 in (1,3):
 for e2 in (1,3):
  for pi in range(7):
   for z0 in range(7):
    for z1 in range(10):
     for z in range(13):
      if not(tri(e1,e2,pi) and tri(e2,z0,z1) and tri(e1,z1,z) and tri(pi,z0,z)): continue
      base=sqrt((pi+1)*(z1+1))*sixj(e1,e2,pi,z0,z,z1)*mu(e1,e2,pi)*mu(pi,z0,z)/(mu(e1,z1,z)*mu(e2,z0,z1))
      data.append(((e1,e2,pi,z0,z1,z),float(wV(e1,e2,pi,z0,z1,z)),base))
found=[co for co in itertools.product(range(2),repeat=6) if all(abs(v-((-1)**(sum(c*q for c,q in zip(co,k))//2) if sum(c*q for c,q in zip(co,k))%2==0 else 9)*b)<1e-9 for k,v,b in data)]
print("W: cases",len(data),"phase exponents (/2) over (e1,e2,pi,z0,z1,z):",found)
print("wV(1,3,2,2,3,2) =",wV(1,3,2,2,3,2), "(Lean #eval: 2/3)")

# V1: the scalar product of two tensor operators of rank k in the pair couplings
def yV(k,a,b,c,d,pi):
    p1,p2,q,p,pk=P(k,c,a),P(k,d,b),P(c,d,pi),P(a,b,pi),P(k,k,0)
    tot=Q(0)
    for al in range(c+1):
      be=q-al
      if not(0<=be<=d): continue
      A=kf(c,d,q)*R(c,d,q,0,al,be)*comb(c,al)*comb(d,be)
      if A==0: continue
      for ga in range(k+1):
        de=k-ga
        B=kf(k,k,pk)*R(k,k,pk,0,ga,de)*comb(k,ga)*comb(k,de)
        if B==0: continue
        for ep in range(a+1):
          t1=R(k,c,p1,ep,ga,al)/kfN(k,c,p1)
          if t1==0: continue
          for ze in range(b+1):
            t2=R(k,d,p2,ze,de,be)/kfN(k,d,p2)
            if t2==0: continue
            tot+=A*B*t1*t2*R(a,b,p,0,ep,ze)/kfN(a,b,p)
    return tot
data=[]
for k in range(0,7,2):
 for a in (1,3,5):
  for b in (1,3,5):
   for c in (1,3,5):
    for d in (1,3,5):
     for pi in range(11):
      if not(tri(k,c,a) and tri(k,d,b) and tri(c,d,pi) and tri(a,b,pi)): continue
      base=sqrt((a+1)*(b+1)/(k+1))*sixj(a,b,pi,d,c,k)*mu(c,d,pi)*mu(k,k,0)/(mu(k,c,a)*mu(k,d,b)*mu(a,b,pi))
      data.append(((k,a,b,c,d,pi),float(yV(k,a,b,c,d,pi)),base))
found=[co for co in itertools.product(range(2),repeat=6) if all(abs(v-((-1)**(sum(c*q for c,q in zip(co,key))//2) if sum(c*q for c,q in zip(co,key))%2==0 else 9)*b)<1e-9 for key,v,b in data)]
print("Y: cases",len(data),"phase exponents (/2) over (k,a,b,c,d,pi):",found)
