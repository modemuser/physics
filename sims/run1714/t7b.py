exec(open('t6.py').read().split("# (1) reversal-law")[0])
from scipy.optimize import minimize
rng=np.random.default_rng(78); KS=[rng.uniform(-3,3,3) for _ in range(5)]; I=np.eye(8)
def sv_inv(nL,nR):   # V_R W = W V_L^T  (inverse type): W V_L^T -> kron(I, V_L)
    SL=coin(nL,u=U0); SR=coinR(nR)
    M=np.vstack([np.kron(VR(k,SR),I)-np.kron(I,tick(k,SL)) for k in KS]); return np.linalg.svd(M,compute_uv=False)[-1]
def sv_dir(nL,nR):   # V_R W = W V_L
    SL=coin(nL,u=U0); SR=coinR(nR)
    M=np.vstack([np.kron(VR(k,SR),I)-np.kron(I,tick(k,SL).T) for k in KS]); return np.linalg.svd(M,compute_uv=False)[-1]
res={}
cases={'n_orig=x':(1,0,0),'n_orig=y':(0,1,0),'n_orig=z':(0,0,1),'n_orig=(1,1,1)':(1,1,1),'generic (.3,-.5,.8)':(.3,-.5,.8)}
for nm,nL in cases.items():
    nL=np.array(nL,float); nL/=np.linalg.norm(nL)
    for lab,f in (('inverse-type',sv_inv),('direct-type',sv_dir)):
        cands=[np.array(v,float) for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),(1,-1,1),(-1,1,1),(1,1,-1)]]+[rng.normal(size=3) for _ in range(200)]
        sc=sorted([(f(nL,v),v/np.linalg.norm(v)) for v in cands],key=lambda t:t[0])[:3]
        b=sc[0]; r=minimize(lambda v:f(nL,v),b[1],method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-14,'maxiter':2000})
        res[nm+' '+lab]=dict(min_sv=float(r.fun),n_R=np.round(r.x/np.linalg.norm(r.x),5).tolist())
        print(nm,lab,res[nm+' '+lab],flush=True)
# full test for (x -> z), inverse type
nL=np.array([1.,0,0]); nR=np.array([0,0,1.]); SL=coin(nL,u=U0); SR=coinR(nR)
M=np.vstack([np.kron(VR(k,SR),I)-np.kron(I,tick(k,SL)) for k in KS]); u,s,vh=np.linalg.svd(M); nd=int((s<1e-9*s[0]).sum()); Ns=[v.reshape(8,8) for v in vh[-nd:]] if nd else []
full=dict(null_dim=nd)
if nd:
    Wm=Ns[0]; Uu,sv_,Vh=np.linalg.svd(Wm); full['singular values of N[0]']=np.round(sv_,4).tolist(); Wo=Uu@Vh
    Zz=np.zeros((8,8)); X=np.block([[Zz,Wo.T],[Wo,Zz]]); U0f=lambda k: np.block([[tick(k,SL),Zz],[Zz,VR(k,SR)]])
    kk=[rng.uniform(-3,3,3) for _ in range(4)]
    full['polar W intertwines']=float(max(abs(VR(k,SR)@Wo-Wo@tick(k,SL).T).max() for k in kk))
    full['X inv']=float(max(abs(X@U0f(k)@X-np.linalg.inv(U0f(k))).max() for k in kk))
    mm=0.37; Mm_=np.cos(mm)*np.eye(16)-1j*np.sin(mm)*X; k=rng.uniform(-2,2,3); Wt=Mm_@U0f(k)
    om=np.angle(np.linalg.eigvals(Wt)); phi=np.angle(np.linalg.eigvals(U0f(k)))
    full['mass law err']=float(max(min(abs(np.cos(w)-np.cos(mm)*np.cos(phi))) for w in om))
    full['W vs real null elements: is W k-independent orthogonal? sv spread']=float(np.ptp(sv_))
res['full pair test x->z']=full; print(full)
json.dump(res,open('t7b_results.json','w'),indent=1)
