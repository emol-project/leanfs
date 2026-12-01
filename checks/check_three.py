# C3: three shells, CSFs (((shell1 shell2) J12) shell3) J. Coefficients of adding one electron, directly by second
# quantization, against the formulas obtained by applying the two-shell theorems twice:
#  shell 1: c1 * X_L(e1; x, y, x') [inner] * X_L(e1; J12, w, J12') [outer]
#  shell 2: (-1)^k1 c2 X_R(e2; x, y, y') [inner] * X_L(e2; J12, w, J12') [outer]
#  shell 3: (-1)^(k1+k2) c3 X_R(e3; J12, w, w') [outer]
import math, itertools
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_general.py')).read().split("def run(")[0]
exec(src)
def run(jm, nmax=3):
    S=len(jm); dd=[m+1 for m in jm]; off=[sum(dd[:i]) for i in range(S)]
    msl=[[m-2*i for i in range(m+1)] for m in jm]
    def orb(sh,mz): return off[sh]+msl[sh].index(mz)
    def shell(sh):
        m=jm[sh]; d=dd[sh]; ms=msl[sh]
        st={(0,0):{0:{():1.0}}}
        for n in range(0,min(d,2)):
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
        return st
    SH=[shell(i) for i in range(S)]
    def wedge(a,b): return {x+y:c*e for x,c in a.items() for y,e in b.items()}
    from functools import lru_cache
    @lru_cache(None)
    def st12(a,b,J,M):
        v={}
        for Ma in SH[0][a]:
            if M-Ma in SH[1][b]: v=lin(v,wedge(SH[0][a][Ma],SH[1][b][M-Ma]),cg(a[1],Ma,b[1],M-Ma,J,M))
        return v
    @lru_cache(None)
    def csf(a,b,J12,c,J,M):
        v={}
        for M12 in range(-J12,J12+1,2):
            if M-M12 in SH[2][c]: v=lin(v,wedge(st12(a,b,J12,M12),SH[2][c][M-M12]),cg(J12,M12,c[1],M-M12,J,M))
        return v
    def states(n):
        return [(a,b,J12,c,J) for a in SH[0] for b in SH[1] for c in SH[2] if a[0]+b[0]+c[0]==n
                for J12 in tri(a[1],b[1]) for J in tri(J12,c[1])]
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
    def formula(sh,t,m):
        (a,b,J12,c,J),(a0,b0,J120,c0,J0)=t,m
        if sh==0:
            if b!=b0 or c!=c0 or a[0]!=a0[0]+1: return 0.0
            return cfp(0,a0[0],a0[1],a[1])*XL(jm[0],a0[1],b0[1],a[1],J120,J12)*XL(jm[0],J120,c0[1],J12,J0,J)
        if sh==1:
            if a!=a0 or c!=c0 or b[0]!=b0[0]+1: return 0.0
            return (-1)**a0[0]*cfp(1,b0[0],b0[1],b[1])*XR(jm[1],a0[1],b0[1],b[1],J120,J12)*XL(jm[1],J120,c0[1],J12,J0,J)
        if a!=a0 or b!=b0 or J12!=J120 or c[0]!=c0[0]+1: return 0.0
        return (-1)**(a0[0]+b0[0])*cfp(2,c0[0],c0[1],c[1])*XR(jm[2],J120,c0[1],c[1],J0,J)
    def direct(sh,t,m):
        (a,b,J12,c,J),(a0,b0,J120,c0,J0)=t,m; w={}
        for mz in msl[sh]:
            if abs(J-mz)<=J0 and (J-mz-J0)%2==0: w=lin(w,create(orb(sh,mz),csf(a0,b0,J120,c0,J0,J-mz)),cg(jm[sh],mz,J0,J-mz,J,J))
        return ip(csf(a,b,J12,c,J,J),w)
    cnt=bad=nz=0
    for n in range(0,nmax):
        for m in states(n):
            for t in states(n+1):
                for sh in range(3):
                    if t[4] not in tri(jm[sh],m[4]): continue
                    dv=direct(sh,t,m); fv=formula(sh,t,m)
                    cnt+=1; nz+=abs(dv)>1e-9; bad+=abs(dv-fv)>1e-9
    print("j =",[str(m)+"/2" for m in jm],": cases",cnt,"nonzero",nz,"bad",bad)
for jm in [(1,1,1),(1,3,1),(3,1,3),(1,3,5),(3,3,3)]:
    run(list(jm))
