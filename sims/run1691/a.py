import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
R={}
rng=np.random.default_rng(3); ks=[rng.uniform(-2.5,2.5,3) for _ in range(4)]
z=np.zeros(3)
R['imag max at rest VL,VR,T1']=[float(np.abs(VL(z).imag).max()),float(np.abs(VR(z).imag).max()),float(np.abs(T1.imag).max())]
R['imag max VL(k), VR(k) random k']=[float(max(np.abs(VL(k).imag).max() for k in ks)),float(max(np.abs(VR(k).imag).max() for k in ks))]
R['|conj VL(k) - VL(-k)|']=float(max(np.abs(VL(k).conj()-VL(-k)).max() for k in ks))
R['|conj VL(k) - VL(k)|']=float(max(np.abs(VL(k).conj()-VL(k)).max() for k in ks))
R['|conj VR(k) - VR(-k)|']=float(max(np.abs(VR(k).conj()-VR(-k)).max() for k in ks))
R['|conj VL(k) - VR(k)|, |conj VL(k) - VR(-k)|']=[float(max(np.abs(VL(k).conj()-VR(k)).max() for k in ks)),float(max(np.abs(VL(k).conj()-VR(-k)).max() for k in ks))]
S8=L57.S8; Rev=L57.Rev
R['reversal law |S8 VL(-k) S8 - VL(k)^-1|']=float(max(np.abs(S8@VL(-k)@S8-np.linalg.inv(VL(k))).max() for k in ks))
R['spectrum of VL(k) closed under conjugation (max mismatch of sorted phases +-)']=float(max(np.abs(np.sort(np.angle(np.linalg.eigvals(VL(k))))+np.sort(np.angle(np.linalg.eigvals(VL(k))))[::-1]).max() for k in ks))
# tick with nu block phase: V_nu = Rev diag(e^{-i nu}A, e^{i nu}B) S8
def Vnu(k,nu):
    A=L57.Astar(k); B=L57.Arev(k)
    Z=np.zeros((4,4)); D=np.block([[np.exp(-1j*nu)*A,Z],[Z,np.exp(1j*nu)*B]])
    return Rev@D@S8
nu=0.37
R['Vnu(k) vs VL(k) at nu=0']=float(np.abs(Vnu(ks[0],0)-VL(ks[0])).max())
R['Vnu(0): imag max (nu=0.37)']=float(np.abs(Vnu(z,nu).imag).max())
R['|conj Vnu(0) - V_-nu(0)|']=float(np.abs(Vnu(z,nu).conj()-Vnu(z,-nu)).max())
# exchange of forward and backward links: Rev conjugation
Rv=Rev
R['|Rev Vnu Rev - V_-nu| at k=0 (exchange of fwd/bwd as conj)']=float(np.abs(Rv@Vnu(z,nu)@Rv-Vnu(z,-nu)).max())
R['|Rev Vnu(k) Rev - V_-nu(-k)^?| (k random)']=float(min(np.abs(Rv@Vnu(ks[0],nu)@Rv-Vnu(-ks[0],-nu)).max(),9))
k=ks[0]; 
tr=np.trace(Vnu(k,nu)); C=np.prod(np.cos(k/2)); S3=np.prod(np.sin(k/2))
R['tr V_nu vs 2(C cos nu + i S3 sin nu) (k random)']=[complex(tr).real,complex(tr).imag,float(2*C*np.cos(nu)),float(2*S3*np.sin(nu))]
R['tr V_nu(-k) imag (odd in k and nu)']=[float(np.trace(Vnu(-k,nu)).imag),float(np.trace(Vnu(k,-nu)).imag)]
# spectrum of Vnu(0): eigenphases
R['eigenphases Vnu(0), nu=0.37']=np.sort(np.angle(np.linalg.eigvals(Vnu(z,nu)))).tolist()
# antiunitary symmetry of the whole 16-dim free tick at rest: K
# family algebra: events
d=D2; H=[event(0,1,d),event(1,2,d),event(2,0,d)]
Rf=np.eye(3)[[0,2,1]].astype(complex)
Hm=[event(0,1,-d),event(1,2,-d),event(2,0,-d)]
R['conj H_ij(delta) = H_ij(-delta)']=float(max(np.abs(H[i].conj()-Hm[i]).max() for i in range(3)))
# K.R maps events to events, reversing cyclic order: R conj(H12) R = H13(delta)?
def ev_set(Hs): return [Hs[0],Hs[1],Hs[2]]
Rc=[Rf@h.conj()@Rf for h in H]   # K.R image
# identify as events on pair: H12->? compare with H[2](pair 2,0) etc
names=['H01','H12','H20']
mp=[]
for i,x in enumerate(Rc):
    for j,y in enumerate(H):
        if np.abs(x-y).max()<1e-12: mp.append((names[i],names[j]))
R['K.R image of each event (equals which event of delta)']=mp
Uf=H[2]@H[1]@H[0]; Ufr=H[0]@H[1]@H[2]
R['K.R Uf (K.R)^-1 = reversed product (dev)']=float(np.abs(Rf@Uf.conj()@Rf-Ufr).max())
R['Uf^-1 = reversed product (dev)']=float(np.abs(np.linalg.inv(Uf)-Ufr).max())
M=Mfam(d); R['K.R M = M (dev)']=float(np.abs(Rf@M.conj()@Rf-M).max()); R['K M = M (dev)']=float(np.abs(M.conj()-M).max())
# flux of loop products: gauge invariant: Im(M10 M21 M02)
R['loop product M10 M21 M02 (arg) and 3 delta']=[float(np.angle(M[1,0]*M[2,1]*M[0,2])),3*d]
# sense reversal = conjugation: flux -> -flux
R['loop product reversed sense M01 M12 M20 (arg)']=float(np.angle(M[0,1]*M[1,2]*M[2,0]))
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:300])
