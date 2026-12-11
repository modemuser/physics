# run 1682 part C3: reflection deformations move only the scalar pair (omega_s) band; its metric response by A1/E/T2
import sys, json
sys.path.insert(0,'<local-path>')
exec(open('<local-path>').read().split("res={}")[0])
k0=0.05
def metric_s(S):
    g=[]
    for n in DIRS:
        n=np.array(n,float); n/=np.linalg.norm(n); v=[]
        for sg in (1,-1):
            k=sg*k0*n; ph=np.abs(np.angle(np.linalg.eigvals(Vgen(k,S)))); t0=theta(k)
            excl=[abs(ph-t0)<1e-7, abs(ph-(np.pi-t0))<1e-7, ph<1e-9, abs(ph-np.pi)<1e-9]
            mask=~(excl[0]|excl[1]|excl[2]|excl[3]); cand=ph[mask]
            if len(cand)==0: cand=np.array([t0])
            v.append(cand.min()**1 if True else 0)
        g.append((v[0]**2+v[1]**2)/(2*k0**2))
    gxx,gyy,gzz,g110,g011,g101=g
    return np.array([gxx,gyy,gzz,g110-(gxx+gyy)/2,g011-(gyy+gzz)/2,g101-(gzz+gxx)/2])
g0=metric_s(S0); eps=1e-3; J=[]
for i in range(8):
    e=np.zeros(8); e[i]=eps; J.append((metric_s(refl(np.ones(8)+e))-metric_s(refl(np.ones(8)-e)))/(2*eps))
J=np.array(J).T; U,s,Vt=np.linalg.svd(J); rk=int((s>1e-6).sum())
Q=U[:,:rk]
def reach(vs): return float(np.mean([np.linalg.norm(Q.T@v)**2/np.linalg.norm(v)**2 for v in vs]))
vA=[np.array([1,1,1,0,0,0.])]; vE=[np.array([1,-1,0,0,0,0.]),np.array([1,1,-2,0,0,0.])]; vT=[np.array([0,0,0,1,0,0.]),np.array([0,0,0,0,1,0.]),np.array([0,0,0,0,0,1.])]
out=dict(g0=list(map(float,g0)),svals=list(map(float,s)),rank=rk,reach_A1=reach(vA),reach_E=reach(vE),reach_T2=reach(vT),sing_dir_weights=[split(U[:,i]).round(5).tolist() for i in range(rk)])
# size scaling with a generic reflection
rng=np.random.default_rng(5); d0=rng.normal(size=8); d0/=np.linalg.norm(d0); rows=[]
for t in [1e-3,1e-2,1e-1]:
    d=metric_s(refl(np.ones(8)+t*d0))-g0; w=split(d); rows.append(dict(t=t,A1=float(w[0]**.5),E=float(w[1]**.5),T2=float(w[2]**.5)))
out['size_scaling']=rows
json.dump(out,open('<local-path>','w'),indent=1); print(json.dumps(out,indent=1))
