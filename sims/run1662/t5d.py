import sys; sys.path.insert(0,'<local-path>')
from t5 import *
R_={}
res=[]
for L in (3,5,7,9,11):
    t1,c1=torus_average(L,4,'flipflop',0); t2,c2=torus_average(L,4,'moving',0)
    res.append((L,t1,t2)); print('Z4 torus L=%d flipflop %.8f moving %.8f'%(L,t1,t2),flush=True)
R_['Z4 torus (L, flip-flop total origin prob, moving-shift)']=res
# D=3 too for completeness
r3=[]
for L in (5,7,9,13):
    t1,c1=torus_average(L,3,'flipflop',0); r3.append((L,t1)); print('Z3 torus L=%d flipflop %.8f'%(L,t1),flush=True)
R_['Z3 torus (L, flip-flop)']=r3
Ls=np.array([x[0] for x in res[1:]],float); ts=np.array([x[1] for x in res[1:]])
A=np.stack([np.ones_like(Ls),Ls**-2,Ls**-3,Ls**-4],1)
sol=np.linalg.lstsq(A,ts,rcond=None)[0]; print('Z4 extrapolation (1,L^-2,L^-3,L^-4):',sol[0])
A=np.stack([np.ones_like(Ls),Ls**-1,Ls**-2,Ls**-3],1); sol2=np.linalg.lstsq(A,ts,rcond=None)[0]; print('Z4 extrapolation (1,L^-1,L^-2,L^-3):',sol2[0])
R_['Z4 extrapolations']=[float(sol[0]),float(sol2[0])]
json.dump(R_,open('results_t5d.json','w'),indent=1)
