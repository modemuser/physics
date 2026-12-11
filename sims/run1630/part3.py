"""Run 1630 part 3: the real T_9 tick-by-tick on n_1+e; detrended arrow coordinate, E8 part norms, Fourier."""
import json, numpy as np
from mpmath import mp, mpf, exp, pi, nstr, sqrt
P=lambda *a: print(*a,flush=True)
D=json.load(open('<local-path>'))
import importlib.util as iu, io, contextlib
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    s=iu.spec_from_file_location('p2','<local-path>'); R=iu.module_from_spec(s); s.loader.exec_module(R)
C=R.C; b=(-1,0,0,-3,0,-2,0,-1)
def pair(u,v): return sum(u[i]*sum(int(C[i,j])*v[j] for j in range(8)) for i in range(8))
out={}
for rec in D['E12_T9']:
    oi=rec['orbit']; k1=[k[0] for k in rec['k']]; e8=[tuple(x) for x in rec['e8']]
    e0=e8[0]; eb=pair(e0,b)
    norms=[pair(x,x) for x in e8]
    others=[k[1:] for k in rec['k']]
    inc=[k1[t+1]-k1[t] for t in range(30)]
    d30=k1[30]-k1[0]
    # fourier of increments
    mean=sum(inc)/30
    z=[abs(sum(inc[t]*np.exp(-2j*np.pi*m*t/30) for t in range(30))/30)*2 for m in range(1,16)]
    # correlation of the increment sequence with ring pairing sequence (T8^t e).b
    from mpmath import mpf
    sq=D['fourier_T8_orbit']
    ring=[r for r in sq if r['orbit']==oi][0]['seq']
    ring_inc=[ring[t] for t in range(30)]
    cc=np.corrcoef(np.array(inc,float),np.array(ring_inc,float))[0,1]
    P("orbit",oi,"e.b(e0)=",eb,"k1(30)-k1(0)=",d30,"|E8 part|^2 over t:",sorted(set(norms)),"other M coeffs nonzero?",any(any(o) for o in others),"mean inc",mean,"corr with ring e.b seq",round(cc,3))
    P("   inc",inc)
    out[oi]={'eb':eb,'d30':d30,'norms':sorted(set(norms)),'inc':inc,'mean':mean}
    # is E8 part 30-periodic
    P("   e8_30==e8_0",e8[30]==e8[0], " distinct E8 parts over a day",len(set(e8[:30])))
json.dump(out,open('<local-path>','w'),default=str)
