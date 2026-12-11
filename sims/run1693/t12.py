import sys; sys.path.insert(0,'<local-path>')
from sect import *
from t4 import tick_gen, C2
from t5 import C2R
def liedim(mats,maxit=6):
    basis=[]; 
    def add(M,B):
        v=M.flatten(); v=np.concatenate([v.real,v.imag])
        if not B: B.append(v/np.linalg.norm(v)) if np.linalg.norm(v)>1e-9 else None; return B
        Q=np.array(B).T; r=v-Q@(Q.T@v)
        if np.linalg.norm(r)>1e-8: B.append(r/np.linalg.norm(r)); return B
        return None
    B=[]; elems=[]
    for M in mats:
        if add(M,B) is not None: elems.append(M)
    for _ in range(maxit):
        new=[]
        for A in elems:
            for M in mats:
                C=A@M-M@A
                if np.abs(C).max()>1e-9 and add(C,B) is not None: new.append(C)
        if not new: break
        elems+=new
    return len(B)
al=1/np.sqrt(5)
for name,(U,S) in (('C2',tick_gen(C2(al),4,np.array([1,0,0,0],complex),'T2')),('C2R',tick_gen(C2R(al),8,np.eye(8)[0],'T2'))):
    for sec in sectors(U):
        H=sec['H']; print(name,'eps',sec['eps'],'dim',sec['dim'],'lie dim of {G1..G4}',liedim(H),' of {G1,G2,G3}',liedim(H[:3]))
    sec=sectors(U)[1]; H=sec['H']
    if name=='C2':
        w,V=np.linalg.eigh(H[3]); 
        for a in range(4): print('G%d in basis of G4:'%(a+1)); print(np.round(V.conj().T@H[a]@V,3))
