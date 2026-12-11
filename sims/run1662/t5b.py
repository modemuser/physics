import sys; sys.path.insert(0,'<local-path>')
from t5 import *
R_={}
# (1) larger N moving shift and extrapolation
Ns=[15,21,31,45,61,81]; tots=[]
for N in Ns:
    t,c=torus_average(N,2,'moving',0); tots.append(t); print('moving',N,t,flush=True)
A=np.array([[1,1/N**2,1/N**3,1/N**4,1/N] for N in Ns][:]); 
for cols in ([0,1,2,3],[0,1,2,3,4]):
    sol=np.linalg.lstsq(A[:,cols],np.array(tots),rcond=None)[0]; print('fit cols',cols,'limit',sol[0],' published',0.5+3/np.pi**2-2/np.pi)
R_['moving Z2: N, total']=list(zip(Ns,tots)); R_['moving Z2 extrapolated total (fit 1,1/N^2,1/N^3,1/N^4)']=float(np.linalg.lstsq(A[:,[0,1,2,3]],np.array(tots),rcond=None)[0][0])
# (2) flip-flop (framework's convention) Z2 torus
ff=[]
for N in (9,15,21,31,45,61):
    t,c=torus_average(N,2,'flipflop',0); ff.append((N,t,c.tolist())); print('flipflop Z2',N,t,np.round(c,6),flush=True)
R_['flip-flop Z2 torus: (N,total, comps)']=ff
json.dump(R_,open('results_t5b.json','w'),indent=1)
