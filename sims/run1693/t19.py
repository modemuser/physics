import sys; sys.path.insert(0,'<local-path>')
from ticks93 import *
def commutant_dim(H):
    n=H[0].shape[0]; I=np.eye(n)
    M=np.vstack([np.kron(h.T,I)-np.kron(I,h) for h in H]); sv=np.linalg.svd(M,compute_uv=False)
    return int((sv<1e-8).sum())
for name,(U,S) in (('C2R',tick_gen(C2R(al),8,np.eye(8)[0],'T2')),('W',tick_gen(Wax(0.5),8,np.eye(8)[0],'T2'))):
    for sec in sectors(U):
        H=sec['H']; w,V=np.linalg.eigh(sum(h@h for h in H)); 
        # moving part
        mv=V[:,w>1e-6]; Hm=[mv.conj().T@h@mv for h in H]
        print(name,'eps',sec['eps'],'dim',sec['dim'],'moving dim',mv.shape[1],'complex commutant dim of {G_a} on whole sector',commutant_dim(H),' on moving part',commutant_dim(Hm))
# E5 slow bands
UE=build_tick(lambda k: (lambda M:M)(np.eye(5)),1)
