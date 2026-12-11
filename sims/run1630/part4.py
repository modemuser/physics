"""Run 1630 part 4: chord per tick, e.Te sum rule, mass table, results.json."""
import json, io, contextlib, importlib.util as iu
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    s=iu.spec_from_file_location('p2','<local-path>'); R=iu.module_from_spec(s); s.loader.exec_module(R)
from mpmath import mp, mpf, sin, cos, pi, nstr, sqrt, asin
mp.dps=40
P=lambda *a: print(*a,flush=True)
C=R.C; T8=R.T8; order=R.order; orbits=R.orbits; table=R.table; ms=R.ms
def pair(u,v): return sum(u[i]*sum(int(C[i,j])*v[j] for j in range(8)) for i in range(8))
def app(M,v): return tuple(int(sum(M[i,j]*v[j] for j in range(8))) for i in range(8))
rows=[]
rmax=max(t['radii'][0] for t in table)
for rank,oi in enumerate(order):
    o=orbits[oi]; r=table[oi]['radii']
    eTe=sorted({pair(v,app(T8,v)) for v in o})
    chk=max(abs(sum(r[i]**2*cos(2*pi*ms[i]/30) for i in range(4))-pair(o[0],app(T8,o[0]))) for _ in [0])
    # r_m^2 cos sum = e.Te for the starting element: orbit-constant
    node=[k+1 for k in range(8) if oi in R.corr[k+1]][0]
    eb=R.__dict__.get('x',None)
    ratio=r[0]/table[order[0]]['radii'][0]
    row={'rank':rank+1,'node':node,'orbit':oi,'r1':nstr(r[0],15),'ratio':nstr(ratio,15),'chord1_2r1sin(pi/30)':nstr(2*r[0]*sin(pi/30),15),
         'sin_theta=r1/rmax':nstr(r[0]/rmax,12),'theta_deg_if_r1/rmax':nstr(asin(r[0]/rmax)*180/pi,8),'eTe_values':eTe,'sumrule_err':nstr(chk,3)}
    rows.append(row); P(row)
D1=json.load(open('<local-path>'))
D2=json.load(open('<local-path>'))
D3=json.load(open('<local-path>'))
json.dump({'part1':D1,'part2':{k:v for k,v in D2.items()},'part3':D3,'mass_table':rows},open('<local-path>','w'),default=str,indent=1)
