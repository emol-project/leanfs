# independent check: second quantization (bitstrings) vs the single formula, two j=1/2 or 3/2 shells
import math
class np:
    sqrt=staticmethod(math.sqrt)
from functools import lru_cache
@lru_cache(None)
def cg(a,ma,b,mb,c,mc):
    # doubled values, Racah formula
    if ma+mb!=mc or abs(ma)>a or abs(mb)>b or abs(mc)>c or c>a+b or c<abs(a-b) or (a+b+c)%2: return 0.0
    f=math.factorial
    j1,j2,j,m1,m2,mm=[q for q in (a,b,c,ma,mb,mc)]
    A=lambda u:(u)//2
    pre=math.sqrt((c+1)*f(A(a+b-c))*f(A(a-b+c))*f(A(-a+b+c))/f(A(a+b+c)+1))
    pre*=math.sqrt(f(A(a+ma))*f(A(a-ma))*f(A(b+mb))*f(A(b-mb))*f(A(c+mc))*f(A(c-mc)))
    s=0
    for k in range(0,A(a+b-c)+1):
        t=[A(a+b-c)-k,A(a-ma)-k,A(b+mb)-k,A(c-b+ma)+k,A(c-a-mb)+k]
        if min(t)<0: continue
        s+=(-1)**k/(f(k)*f(t[0])*f(t[1])*f(t[2])*f(t[3])*f(t[4]))
    return pre*s
def run(m):
    d=m+1; ms=[m-2*i for i in range(d)]; N=2*d
    # orbitals 0..d-1 shell1, d..2d-1 shell2; det = sorted tuple
    def create(p,v):
        o={}
        for D,c in v.items():
            if p in D: continue
            k=sum(1 for x in D if x<p); o[tuple(sorted(D+(p,)))]=o.get(tuple(sorted(D+(p,))),0)+(-1)**k*c
        return o
    def ann(p,v):
        o={}
        for D,c in v.items():
            if p not in D: continue
            k=D.index(p); E=D[:k]+D[k+1:]; o[E]=o.get(E,0)+(-1)**k*c
        return o
    def lin(a,b,s=1):
        o=dict(a)
        for k,c in b.items(): o[k]=o.get(k,0)+s*c
        return o
    def scale(a,s): return {k:s*c for k,c in a.items()}
    def ip(a,b): return sum(c*b.get(k,0) for k,c in a.items())
    # states of shell, offset off, n=0,1,2 : {(n,J)}: list over M (J..-J) unique J for n<=2
    def shell(off):
        st={(0,0):{0:{():1.0}},(1,m):{ms[i]:{(off+i,):1.0} for i in range(d)}}
        for J in range(0,2*m+1,4):
            st[(2,J)]={}
            for M in range(-J,J+1,2):
                v={}
                for i in range(d):
                    for k in range(d):
                        if ms[i]+ms[k]==M: v=lin(v,create(off+i,{(off+k,):1.0}),cg(m,ms[i],m,ms[k],J,M))
                v={k:c for k,c in v.items() if abs(c)>1e-12}
                st[(2,J)][M]=scale(v,1/np.sqrt(ip(v,v)))
        return st
    A=shell(0);B=shell(d)
    def wedge(a,b):
        return {x+y:c*e for x,c in a.items() for y,e in b.items()}
    def csf(a,b,J,M):
        v={}
        for Ma in A[a]:
            Mb=M-Ma
            if Mb in B[b]: v=lin(v,wedge(A[a][Ma],B[b][Mb]),cg(a[1],Ma,b[1],Mb,J,M))
        return v
    def tri(a,b): return range(abs(a-b),a+b+1,2)
    # normalized CFP: <J r'| create (v x r)_J'> coefficient, by projecting
    def cfp(st,off,n,x,x2):
        M=x2; w={}
        for i in range(d):
            if M-ms[i] in st[(n,x)]: w=lin(w,create(off+i,st[(n,x)][M-ms[i]]),cg(m,ms[i],x,M-ms[i],x2,M))
        # create(e x r)_{x2} = c * |x2>
        return ip(st[(n+1,x2)][M],w)
    # recoupling with orthonormal CG: (coup x' y)( (coup e x)x' (v . ) y ) on (x y)z0 coupled with v to z
    def XL(x,y,x2,z0,z):
        tot=0;M=z
        for me in ms:
            for mx in range(-x,x+1,2):
                for my in range(-y,y+1,2):
                    if me+mx+my==M: tot+=cg(m,me,x,mx,x2,me+mx)*cg(x2,me+mx,y,my,z,M)*cg(x,mx,y,my,z0,mx+my)*cg(m,me,z0,mx+my,z,M) if abs(mx+my)<=z0 and abs(me+mx)<=x2 else 0
        return tot
    def XR(x,y,y2,z0,z):
        tot=0;M=z
        for me in ms:
            for mx in range(-x,x+1,2):
                for my in range(-y,y+1,2):
                    if me+mx+my==M and abs(mx+my)<=z0 and abs(me+my)<=y2: tot+=cg(m,me,y,my,y2,me+my)*cg(x,mx,y2,me+my,z,M)*cg(x,mx,y,my,z0,mx+my)*cg(m,me,z0,mx+my,z,M)
        return tot
    cnt=0;bad=0;nz=0
    for k in (0,1):
      for l in (0,1):
        for (a,x) in [s for s in A if s[0]==k]:
         for (b,y) in [s for s in B if s[0]==l]:
          for (a2,x2) in [s for s in A if s[0]==k+1]:
           for (b2,y2) in [s for s in B if s[0]==l+1]:
            for z in range(0,4*m+1):
                if z not in tri(x2,y) or z not in tri(x,y2): continue
                t=csf((k+1,x2),(l,y),z,z); s=csf((k,x),(l+1,y2),z,z)
                h={}
                for i in range(d): h=lin(h,create(i,ann(d+i,s)))
                direct=ip(t,h)
                f=(-1)**k*cfp(A,0,k,x,x2)*cfp(B,d,l,y,y2)*sum(XL(x,y,x2,z0,z)*XR(x,y,y2,z0,z) for z0 in tri(x,y) if z in tri(m,z0))
                cnt+=1; nz+=abs(direct)>1e-9; bad+=abs(direct-f)>1e-9
                if abs(direct-f)>1e-9: print(k,l,x,y,x2,y2,z,direct,f)
    print("m",m,"cases",cnt,"nonzero",nz,"bad",bad)
run(1);run(3)
