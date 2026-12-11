# run 1699 task B2c: the classical count walk (9/16 back, 1/16 to each of the other seven; counts as independent walkers).
import os
os.environ['OMP_NUM_THREADS']='1'
import sys
sys.path.insert(0,'<local-path>')
from lib90 import *
T=(S8**2)                      # transition probabilities T_ij = S_ij^2
print('T rows sum',T.sum(0)[:3],T.sum(1)[:3],'diag',T[0,0],'off',T[0,1])
def Mk(k): return Rev@D(np.asarray(k,float))@T
out={}
for name,d in [('z',(0,0,1)),('111',(1,1,1)),('110',(1,1,0))]:
    d=np.array(d,float);d/=np.linalg.norm(d)
    rows=[]
    for kmag in [0.02,0.05,0.1,0.2,0.4]:
        ev=np.linalg.eigvals(Mk(kmag*d)); ev=ev[np.argsort(-np.abs(ev))]
        lam=ev[0]; rows.append((kmag,float(abs(lam)),float(np.angle(lam)),float((1-abs(lam))/kmag**2),[ (round(float(abs(e)),4),round(float(np.angle(e)),4)) for e in ev[1:4]]))
    out[name]=rows
    print(name)
    for r in rows: print('  k=%.2f |lam1|=%.6f arg=%.2e (1-|lam|)/k^2=%.5f  next:'%r[:4],r[4])
# eigenvalues at k=0
ev0=np.linalg.eigvals(Mk(np.zeros(3))); print('k=0 eigenvalues',np.round(np.sort_complex(ev0),4))
# is any eigenvalue on the unit circle at k != 0 with arg != 0 ? scan random k
rng=np.random.default_rng(3); mx=0
for _ in range(2000):
    k=rng.uniform(-2,2,3); ev=np.linalg.eigvals(Mk(k)); 
    for e in ev:
        if abs(np.angle(e))>0.01: mx=max(mx,abs(e))
print('largest modulus of an eigenvalue with nonzero phase over 2000 random k:',mx)
# diffusion constant D from small k: lam ~ 1 - D k^2 ; wave number of response to a source oscillating at Omega: kappa=sqrt(Omega/(2D))(1-i): decay length
D=out['z'][0][3]
for Om in [0.1,0.01,1e-3]:
    print('Omega %.3g: decay length of the response sqrt(2D/Omega) = %.2f cube sides (D=%.4f)'%(Om,np.sqrt(2*D/Om),D))
