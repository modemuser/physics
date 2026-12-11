import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
S8=L57.S8; Rev=L57.Rev
def Vnu(k,nu):
    A=L57.Astar(k); B=L57.Arev(k); Z=np.zeros((4,4))
    return Rev@np.block([[np.exp(-1j*nu)*A,Z],[Z,np.exp(1j*nu)*B]])@S8
rng=np.random.default_rng(5); ks=[rng.uniform(-2.5,2.5,3) for _ in range(4)]; nu=0.37; R={}
R['Rev unitary perm? |Rev^2-1|, Rev real']=[float(np.abs(Rev@Rev-np.eye(8)).max()),float(np.abs(Rev.imag).max())]
R['K: |conj Vnu(k) - V_-nu(k)| (k random)']=float(max(np.abs(Vnu(k,nu).conj()-Vnu(k,-nu)).max() for k in ks))
R['|Rev Vnu(k) Rev - V_-nu(k)|']=float(max(np.abs(Rev@Vnu(k,nu)@Rev-Vnu(k,-nu)).max() for k in ks))
R['|Rev Vnu(k) Rev - V_-nu(-k)|']=float(max(np.abs(Rev@Vnu(k,nu)@Rev-Vnu(-k,-nu)).max() for k in ks))
R['|S8 Vnu(-k) S8 - Vnu(k)^-1| (reversal law with nu)']=float(max(np.abs(S8@Vnu(-k,nu)@S8-np.linalg.inv(Vnu(k,nu))).max() for k in ks))
R['|S8 Vnu(-k) S8 - V_-nu(k)^-1|']=float(max(np.abs(S8@Vnu(-k,nu)@S8-np.linalg.inv(Vnu(k,-nu))).max() for k in ks))
R['|S8 Vnu(k) S8 - V_-nu(k)^-1|? (T1-like)']=float(max(np.abs(S8@Vnu(k,nu)@S8-np.linalg.inv(Vnu(k,-nu))).max() for k in ks))
# does Rev sit in S8's commutant, i.e. is S8 Rev = Rev S8
R['[S8,Rev]']=float(np.abs(S8@Rev-Rev@S8).max())
# eigenphases of Vnu(k): +-w symmetric?
k=ks[0]; ph=np.sort(np.angle(np.linalg.eigvals(Vnu(k,nu)))); ph0=np.sort(np.angle(np.linalg.eigvals(Vnu(k,0))))
R['eig phases Vnu(k) nu=.37']=ph.tolist(); R['eig phases V(k) nu=0']=ph0.tolist()
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:300])
