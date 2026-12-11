import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np
sys.path.insert(0,"<local-path>")
from lib import links,S8
exec(open("<local-path>").read().split("pi=np.pi")[0])
pi=np.pi
p=rng.uniform(-3,3,4)
S=coin(0,0,pi,pi)   # block: sums kept (beta=0), all in-four differences flipped
Um=U(p,S); w,V=np.linalg.eig(Um)
# flat eigenvalues of block: those at +-1 constant (check at other p)
p2=rng.uniform(-3,3,4); w2=np.linalg.eigvals(U(p2,S))
flat=[i for i in range(8) if any(abs(w[i]-x)<1e-9 for x in w2)]
print("flat idx",flat,[np.round(w[i],4) for i in flat])
# flat subspace
F=V[:,flat]; Qf,_=np.linalg.qr(F)
sf=np.r_[np.ones(4),np.zeros(4)]; sb=np.r_[np.zeros(4),np.ones(4)]
print("overlap of flat space with sum_f, sum_b, (should be 0):",np.linalg.norm(Qf.conj().T@sf),np.linalg.norm(Qf.conj().T@sb))
# S8 frozen space at same p: eigenvalues +-1 of S8 U that are constant
S0=S8(q); U0=U(p,S0); w0,V0=np.linalg.eig(U0); w02=np.linalg.eigvals(U(p2,S0))
fl0=[i for i in range(8) if any(abs(w0[i]-x)<1e-9 for x in w02)]
F0=V0[:,fl0]; Q0,_=np.linalg.qr(F0)
# is block-flat space inside S8-frozen space?
proj=Q0@(Q0.conj().T@Qf); print("S8 frozen dim",len(fl0),"block flat dim",len(flat),"block flat inside S8 frozen: residual",np.linalg.norm(Qf-proj))
# edge amplitudes: tail amounts a_i = psi(y,+n_i) i.e. links 0..3 ; A_w = sum a_i
print("sum of tail amounts on block-flat vectors (A_w):",np.abs(sf@Qf).max())
