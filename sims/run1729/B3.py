import sys,json
sys.path.insert(0,"<local-path>")
from lib import *
x=sp.symbols('x')
inv={k:{int(a):b for a,b in v.items()} for k,v in json.load(open('sims/run1729/B_inv.json')).items()}
g=inv['det Gram(n_1..n_q)']; print('det Gram(n_1..n_q) N=9..20:',[g[N] for N in range(9,21)], ' (expect (9-N)*? ; E_N det =',[9-N for N in range(9,21)],')')
print('cox(1):',[inv['cox(1)'][N] for N in range(9,16)],' cox(-1):',[inv['cox(-1)'][N] for N in range(9,16)])
print('Norm(zeta30^3-zeta30-1)=',sp.resultant(sp.cyclotomic_poly(30,x),x**3-x-1,x))
for d in (30,):
    print('Res(cox_N,Phi_30) for N=9..70 nonzero only where Phi30|cox:', {N:inv['Res(cox,Phi_30)'][N] for N in range(9,61) if True and N in (36,37,38,39,40,41)})
# near misses: list for each invariant the 3 (shift) with most equal pts & values of those equal pts
vp={int(k):v for k,v in json.load(open('sims/run1729/vp_E8_60.json')).items()}
for name,v in inv.items():
    for s in range(-6,7):
        eqN=[N for N in range(9,61) if 1<=N-8+s<=60 and v[N]==vp[N-8+s] and v[N]!=0]
        if len(eqN)>=2: print('equal at several N:',name,'shift',s,eqN,[v[N] for N in eqN])
# period-15 / degree-8 polynomial growth of invariants: fit degree 8 on class mod 30 using N=9..60 insufficient; skip.
# growth check: log-log slope of each invariant between N=30 and 60
import math
for name,v in inv.items():
    a=abs(v[30]);b=abs(v[60])
    if a>0 and b>0: print('%-28s |I_30|=%s |I_60|=%s ln-slope %.2f'%(name,a,b,math.log(b/a)/math.log(2)))
print('Vp_52/Vp_22 ln-slope',math.log(vp[52]/vp[22])/math.log(52/22))
