# Two-body elements in two shells, random rotation invariant g: direct second quantization against
# two_body_orth (sum G c c, orthonormal CG conventions) with c from create2_value, one-electron
# formulas C^L = c X_L, C^R = (-1)^k c' X_R (orthonormal CG couplings, nu = 1) and the recoupling W.
import math
import os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_hop.py')).read().split("def run(m):")[0])
def run(m):
    d=m+1; ms=[m-2*i for i in range(d)]
    def create(p,v):
        o={}
        for D,c in v.items():
            if p in D: continue
            k=sum(1 for x in D if x<p); K=tuple(sorted(D+(p,))); o[K]=o.get(K,0)+(-1)**k*c
        return o
    def lin(a,b,s=1):
        o=dict(a)
        for k,c in b.items(): o[k]=o.get(k,0)+s*c
        return o
    def scale(a,s): return {k:s*c for k,c in a.items()}
    def ip(a,b): return sum(c*b.get(k,0) for k,c in a.items())
    def tri(a,b): return range(abs(a-b),a+b+1,2)
    def shell(off):
        st={(0,0):{0:{():1.0}},(1,m):{ms[i]:{(off+i,):1.0} for i in range(d)}}
        for n in range(1,d):
            for (nn,J0) in [k for k in list(st) if k[0]==n]:
                for J in tri(J0,m):
                    if (n+1,J) in st: continue
                    st2={}
                    for M in range(-J,J+1,2):
                        v={}
                        for i in range(d):
                            if M-ms[i] in st[(n,J0)]: v=lin(v,create(off+i,st[(n,J0)][M-ms[i]]),cg(m,ms[i],J0,M-ms[i],J,M))
                        v={k:c for k,c in v.items() if abs(c)>1e-12}
                        nv=ip(v,v)
                        if nv<1e-12: st2=None; break
                        st2[M]=scale(v,1/math.sqrt(nv))
                    if st2: st[(n+1,J)]=st2
        return st
    A=shell(0);B=shell(d)
    def wedge(a,b): return {x+y:c*e for x,c in a.items() for y,e in b.items()}
    def csf(a,b,J,M):
        v={}
        for Ma in A[a]:
            if M-Ma in B[b]: v=lin(v,wedge(A[a][Ma],B[b][M-Ma]),cg(a[1],Ma,b[1],M-Ma,J,M))
        return v
    def offs(sh): return 0 if sh==0 else d
    # one-electron create coefficient, directly: <t| [a+_{shell} (x) m]_z >
    def C1dir(sh,t,mm,z1,z):
        (a,b,Jz),(a0,b0,J0)=t,mm
        if Jz!=z: return 0
        tot=0
        w={}
        for i in range(d):
            for M0 in range(-J0,J0+1,2):
                if ms[i]+M0==z: w=lin(w,create(offs(sh)+i,csf(a0,b0,J0,M0)),cg(m,ms[i],J0,M0,z,z))
        return ip(csf(a,b,z,z),w)
    def cfp(st,off,n,x,x2):
        M=x2; w={}
        for i in range(d):
            if M-ms[i] in st[(n,x)]: w=lin(w,create(off+i,st[(n,x)][M-ms[i]]),cg(m,ms[i],x,M-ms[i],x2,M))
        return ip(st[(n+1,x2)][M],w)
    def XLf(x,y,x2,z0,z):
        return sum(cg(m,me,x,mx,x2,me+mx)*cg(x2,me+mx,y,my,z,z)*cg(x,mx,y,my,z0,mx+my)*cg(m,me,z0,mx+my,z,z)
                   for me in ms for mx in range(-x,x+1,2) for my in range(-y,y+1,2) if me+mx+my==z)
    def XRf(x,y,y2,z0,z):
        return sum(cg(m,me,y,my,y2,me+my)*cg(x,mx,y2,me+my,z,z)*cg(x,mx,y,my,z0,mx+my)*cg(m,me,z0,mx+my,z,z)
                   for me in ms for mx in range(-x,x+1,2) for my in range(-y,y+1,2) if me+mx+my==z)
    # one-electron coefficient by the formulas of Transfer (create_left, create_right)
    def C1f(sh,t,mm,z1,z):
        (a,b,Jz),(a0,b0,J0)=t,mm
        if sh==0:
            if b!=b0 or a[0]!=a0[0]+1: return 0
            return cfp(A,0,a0[0],a0[1],a[1])*XLf(a0[1],b0[1],a[1],J0,z)
        if a!=a0 or b[0]!=b0[0]+1: return 0
        return (-1)**a0[0]*cfp(B,d,b0[0],b0[1],b[1])*XRf(a0[1],b0[1],b[1],J0,z)
    def W(pi,z0,z1,z):
        return sum(cg(m,m2,z0,M0,z1,m2+M0)*cg(m,m1,z1,m2+M0,z,z)*cg(m,m1,m,m2,pi,m1+m2)*cg(pi,m1+m2,z0,M0,z,z)
                   for m1 in ms for m2 in ms for M0 in range(-z0,z0+1,2) if m1+m2+M0==z)
    def states(n):
        out=[]
        for (ka,xa) in A:
            for (kb,xb) in B:
                if ka+kb==n:
                    for J in tri(xa,xb): out.append(((ka,xa),(kb,xb),J))
        return out
    import random
    random.seed(1)
    nb=2*d
    def shellidx(p): return 0 if p<d else 1
    def mof(p): return ms[p%d]
    pis=list(tri(m,m))
    labs=[(0,0),(0,1),(1,0),(1,1)]
    G={pi:{(a,b):random.uniform(-1,1) for a in labs for b in labs} for pi in pis}
    def cgp(a,p,q,pi,M):
        if (shellidx(p),shellidx(q))!=a: return 0.0
        return cg(m,mof(p),m,mof(q),pi,M) if mof(p)+mof(q)==M else 0.0
    gm={}
    for p in range(nb):
     for q in range(nb):
      for r in range(nb):
       for s in range(nb):
        v=0.0
        for pi in pis:
          M=mof(p)+mof(q)
          if M!=mof(r)+mof(s) or abs(M)>pi: continue
          for a in labs:
            ca=cgp(a,p,q,pi,M)
            if ca==0: continue
            for b in labs:
              v+=G[pi][(a,b)]*ca*cgp(b,r,s,pi,M)
        if abs(v)>1e-14: gm[(p,q,r,s)]=v
    def ann(p,v):
        o={}
        for D,c in v.items():
            if p not in D: continue
            k=D.index(p); E=D[:k]+D[k+1:]; o[E]=o.get(E,0)+(-1)**k*c
        return o
    def twobody(v):
        o={}
        for (p,q,r,s),g in gm.items():
            o=lin(o,create(p,create(q,ann(s,ann(r,v)))),g)
        return o
    # pair coefficient c(a, pi; t, mm) by the formula of create2_value (one-electron formulas and W)
    def cpair(a,pi,t,mm):
        z=t[2]; z0=mm[2]; f=0
        for mp in states(mm[0][0]+mm[1][0]+1):
            z1=mp[2]
            if z1 not in tri(m,z0) or z not in tri(m,z1): continue
            f+=C1f(a[0],t,mp,z1,z)*C1f(a[1],mp,mm,z0,z1)*W(pi,z0,z1,z)
        return f
    cnt=bad=nz=0
    for n in (0,1):
        for t in states(n+2):
            for s in states(n+2):
                z=t[2]
                if s[2]!=z: continue
                direct=ip(csf(t[0],t[1],z,z),twobody(csf(s[0],s[1],z,z)))
                f=0
                for pi in pis:
                    for a in labs:
                        for b in labs:
                            if G[pi][(a,b)]==0: continue
                            for mm in states(n):
                                if z not in tri(pi,mm[2]): continue
                                f+=G[pi][(a,b)]*cpair(a,pi,t,mm)*cpair(b,pi,s,mm)
                cnt+=1; nz+=abs(direct)>1e-9; bad+=abs(direct-f)>1e-9
                if abs(direct-f)>1e-9 and bad<4: print(" mismatch",n,t,s,direct,f)
    print("j=%d/2: two-body elements %d nonzero %d bad %d"%(m,cnt,nz,bad))
run(1); run(3)
