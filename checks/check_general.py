# N1: two shells with any j1, j2 (doubled m1, m2), up to 4 electrons. Direct second quantization (Slater
# determinants) against the formulas proved in Lean, with orthonormal Condon-Shortley couplings (nu = 1):
#  one electron:  create_left = c X_L, create_right = (-1)^k c' X_R        (Transfer)
#  one-body hop:  b (-1)^k c c' sum X_L X_R                               (Hop, same j)
#  pairs:         create2_value = sum C1 C2 W                             (PairCreate)
#  two-body:      two_body_orth = sum G c c                               (PairCreate)
import math, random, sys
from functools import lru_cache
@lru_cache(None)
def cg(a,ma,b,mb,c,mc):
    if ma+mb!=mc or abs(ma)>a or abs(mb)>b or abs(mc)>c or c>a+b or c<abs(a-b) or (a+b+c)%2: return 0.0
    if (a+ma)%2 or (b+mb)%2 or (c+mc)%2: return 0.0
    f=math.factorial; A=lambda u:u//2
    pre=math.sqrt((c+1)*f(A(a+b-c))*f(A(a-b+c))*f(A(-a+b+c))/f(A(a+b+c)+1))
    pre*=math.sqrt(f(A(a+ma))*f(A(a-ma))*f(A(b+mb))*f(A(b-mb))*f(A(c+mc))*f(A(c-mc)))
    s=0
    for k in range(0,A(a+b-c)+1):
        t=[A(a+b-c)-k,A(a-ma)-k,A(b+mb)-k,A(c-b+ma)+k,A(c-a-mb)+k]
        if min(t)<0: continue
        s+=(-1)**k/(f(k)*f(t[0])*f(t[1])*f(t[2])*f(t[3])*f(t[4]))
    return pre*s
def tri(a,b): return range(abs(a-b),a+b+1,2)
def lin(a,b,s=1):
    o=dict(a)
    for k,c in b.items(): o[k]=o.get(k,0)+s*c
    return o
def scale(a,s): return {k:s*c for k,c in a.items()}
def ip(a,b): return sum(c*b.get(k,0) for k,c in a.items())
def create(p,v):
    o={}
    for D,c in v.items():
        if p in D: continue
        k=sum(1 for x in D if x<p); K=tuple(sorted(D+(p,))); o[K]=o.get(K,0)+(-1)**k*c
    return o
def ann(p,v):
    o={}
    for D,c in v.items():
        if p not in D: continue
        k=D.index(p); E=D[:k]+D[k+1:]; o[E]=o.get(E,0)+(-1)**k*c
    return o
def run(m1,m2,nmax=4):
    jm=[m1,m2]; dd=[m1+1,m2+1]; off=[0,m1+1]
    msl=[[m-2*i for i in range(m+1)] for m in jm]
    def orb(sh,mz): return off[sh]+msl[sh].index(mz)
    def shell(sh):
        m=jm[sh]; d=dd[sh]; ms=msl[sh]
        st={(0,0):{0:{():1.0}}}
        for n in range(0,min(d,3)):
            for (nn,J0) in [k for k in list(st) if k[0]==n]:
                for J in tri(J0,m):
                    if (n+1,J) in st: continue
                    st2={}
                    for M in range(-J,J+1,2):
                        v={}
                        for mz in ms:
                            if M-mz in st[(n,J0)]: v=lin(v,create(orb(sh,mz),st[(n,J0)][M-mz]),cg(m,mz,J0,M-mz,J,M))
                        v={k:c for k,c in v.items() if abs(c)>1e-12}
                        nv=ip(v,v)
                        if nv<1e-12: st2=None; break
                        st2[M]=scale(v,1/math.sqrt(nv))
                    if st2: st[(n+1,J)]=st2
        # multiplicity check: number of states per (n,J) must be 1 (dimension count)
        return st
    SH=[shell(0),shell(1)]
    for sh in (0,1):
        for n in range(1,min(dd[sh],3)+1):
            tot=sum(J+1 for (k,J) in SH[sh] if k==n); assert tot==math.comb(dd[sh],n),("multiplicity",jm[sh],n)
    def wedge(a,b): return {x+y:c*e for x,c in a.items() for y,e in b.items()}
    @lru_cache(None)
    def csfc(a,b,J,M):
        v={}
        for Ma in SH[0][a]:
            if M-Ma in SH[1][b]: v=lin(v,wedge(SH[0][a][Ma],SH[1][b][M-Ma]),cg(a[1],Ma,b[1],M-Ma,J,M))
        return v
    def csf(a,b,J,M): return csfc(a,b,J,M)
    def states(n):
        return [(a,b,J) for a in SH[0] for b in SH[1] if a[0]+b[0]==n for J in tri(a[1],b[1])]
    @lru_cache(None)
    def cfp(sh,n,x,x2):
        m=jm[sh]; w={}
        for mz in msl[sh]:
            if x2-mz in SH[sh][(n,x)]: w=lin(w,create(orb(sh,mz),SH[sh][(n,x)][x2-mz]),cg(m,mz,x,x2-mz,x2,x2))
        return ip(SH[sh][(n+1,x2)][x2],w)
    @lru_cache(None)
    def XL(e,x,y,x2,z0,z):
        return sum(cg(e,me,x,mx,x2,me+mx)*cg(x2,me+mx,y,my,z,z)*cg(x,mx,y,my,z0,mx+my)*cg(e,me,z0,mx+my,z,z)
                   for me in range(-e,e+1,2) for mx in range(-x,x+1,2) for my in range(-y,y+1,2) if me+mx+my==z)
    @lru_cache(None)
    def XR(e,x,y,y2,z0,z):
        return sum(cg(e,me,y,my,y2,me+my)*cg(x,mx,y2,me+my,z,z)*cg(x,mx,y,my,z0,mx+my)*cg(e,me,z0,mx+my,z,z)
                   for me in range(-e,e+1,2) for mx in range(-x,x+1,2) for my in range(-y,y+1,2) if me+mx+my==z)
    @lru_cache(None)
    def W(e1,e2,pi,z0,z1,z):
        return sum(cg(e2,m2,z0,M0,z1,m2+M0)*cg(e1,m1,z1,m2+M0,z,z)*cg(e1,m1,e2,m2,pi,m1+m2)*cg(pi,m1+m2,z0,M0,z,z)
                   for m1 in range(-e1,e1+1,2) for m2 in range(-e2,e2+1,2) for M0 in range(-z0,z0+1,2) if m1+m2+M0==z)
    def C1(sh,t,mm):
        (a,b,z),(a0,b0,z0)=t,mm
        if sh==0:
            if b!=b0 or a[0]!=a0[0]+1: return 0.0
            return cfp(0,a0[0],a0[1],a[1])*XL(jm[0],a0[1],b0[1],a[1],z0,z)
        if a!=a0 or b[0]!=b0[0]+1: return 0.0
        return (-1)**a0[0]*cfp(1,b0[0],b0[1],b[1])*XR(jm[1],a0[1],b0[1],b[1],z0,z)
    def C1dir(sh,t,mm):
        (a,b,z),(a0,b0,z0)=t,mm; w={}
        for mz in msl[sh]:
            if abs(z-mz)<=z0 and (z-mz-z0)%2==0: w=lin(w,create(orb(sh,mz),csf(a0,b0,z0,z-mz)),cg(jm[sh],mz,z0,z-mz,z,z))
        return ip(csf(a,b,z,z),w)
    res={}
    # one electron
    cnt=bad=0
    for n in range(0,nmax):
        for mm in states(n):
            for t in states(n+1):
                if t[2] not in tri(jm[0],mm[2]) and t[2] not in tri(jm[1],mm[2]): continue
                for sh in (0,1):
                    if t[2] not in tri(jm[sh],mm[2]): continue
                    cnt+=1; bad+=abs(C1(sh,t,mm)-C1dir(sh,t,mm))>1e-9
    res['one-electron']=(cnt,bad)
    # hop (same j only): <t| sum_m a+_{1m} a_{2m} |s>
    if m1==m2:
        cnt=bad=0
        for n in range(1,nmax+1):
            for t in states(n):
                for s in states(n):
                    if t[2]!=s[2] or t[0][0]!=s[0][0]+1: continue
                    z=t[2]; h={}
                    for mz in msl[0]: h=lin(h,create(orb(0,mz),ann(orb(1,mz),csf(s[0],s[1],z,z))))
                    direct=ip(csf(t[0],t[1],z,z),h)
                    f=sum(C1(0,t,mm)*C1(1,s,mm) for mm in states(n-1))
                    cnt+=1; bad+=abs(direct-f)>1e-9
        res['hop']=(cnt,bad)
    # two-body with random G
    random.seed(2)
    labs=[(0,0),(0,1),(1,0),(1,1)]
    G={}
    for a in labs:
        for b in labs:
            for pi in tri(jm[a[0]],jm[a[1]]):
                if pi in tri(jm[b[0]],jm[b[1]]): G[(pi,a,b)]=random.uniform(-1,1)
    gm={}
    allorb=[(sh,mz) for sh in (0,1) for mz in msl[sh]]
    for (sp,mp) in allorb:
     for (sq,mq) in allorb:
      for (sr,mr) in allorb:
       for (ss,mss) in allorb:
        if mp+mq!=mr+mss: continue
        M=mp+mq; v=0.0
        for (pi,a,b),g in G.items():
            if a!=(sp,sq) or b!=(sr,ss) or abs(M)>pi: continue
            v+=g*cg(jm[sp],mp,jm[sq],mq,pi,M)*cg(jm[sr],mr,jm[ss],mss,pi,M)
        if abs(v)>1e-14: gm[(orb(sp,mp),orb(sq,mq),orb(sr,mr),orb(ss,mss))]=v
    def twobody(v):
        o={}
        for (p,q,r,s),g in gm.items(): o=lin(o,create(p,create(q,ann(s,ann(r,v)))),g)
        return o
    def cpair(a,pi,t,mm):
        z=t[2]; z0=mm[2]; f=0.0
        for mp in states(mm[0][0]+mm[1][0]+1):
            f+=C1(a[0],t,mp)*C1(a[1],mp,mm)*W(jm[a[0]],jm[a[1]],pi,z0,mp[2],z)
        return f
    cnt=bad=nzc=0
    for n in range(0,nmax-1):
        for t in states(n+2):
            for s in states(n+2):
                z=t[2]
                if s[2]!=z: continue
                direct=ip(csf(t[0],t[1],z,z),twobody(csf(s[0],s[1],z,z)))
                f=0.0
                for (pi,a,b),g in G.items():
                    for mm in states(n):
                        if z in tri(pi,mm[2]): f+=g*cpair(a,pi,t,mm)*cpair(b,pi,s,mm)
                cnt+=1; nzc+=abs(direct)>1e-9; bad+=abs(direct-f)>1e-9
    res['two-body']=(cnt,bad,nzc)
    print("j1=%d/2 j2=%d/2:"%(m1,m2), res); sys.stdout.flush()
    return res
for m1,m2 in [(1,1),(1,3),(3,1),(3,3),(1,5),(3,5),(5,3),(5,5)]:
    run(m1,m2)
