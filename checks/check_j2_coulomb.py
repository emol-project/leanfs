# j^2 reduction of coulomb_shell_sixj: factor*Chat^2 = 2 with c2^2 = nu(e,0;e), c1^2 = 2 nu(e,e;J).
import sys
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_6j.py')).read(); exec(src[:src.index("cnt=bad=0")])
from math import isclose
def nu(m,J0,J): return mu(m,J0,J)**2*(J+1)/((m+1)*(J0+1))
cnt=bad=0
for e in range(1,12):
  for J in range(0,2*e+1,2):
    c2sq=nu(e,0,e); c1sq=2*nu(e,e,J)
    chat2=c1sq*c2sq*(e+1)*sixj(e,e,J,0,J,e)**2/(mu(e,e,J)**2*mu(e,0,e)**2)
    val=(J+1)*1*(e+1)**2/(J+1)*chat2
    cnt+=1; bad+= not isclose(val,2,rel_tol=1e-9)
    cnt+=1; bad+= not isclose(sixj(e,e,J,0,J,e)**2,1/((e+1)*(J+1)),rel_tol=1e-9)
print(cnt,"cases,",bad,"bad")
