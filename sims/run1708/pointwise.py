import sys; sys.path.insert(0,'<local-path>')
from search import *
def pointwise(Uf,d,label,qs,nks=2,nstart=8,eps_list=(1,-1)):
    """for generic fixed k: does a J (any k-dependence allowed) with J V(k) = eps V'(Rk+q) J and J^2=-1 (real) / U Ubar=-1 (antiunitary) exist?"""
    Rs=hyperoct(d); out=[]; 
    for ik in range(nks):
        k=rng.uniform(-1.2,1.2,d); n=Uf(k).shape[0]
        for iR,R in enumerate(Rs):
            for q in qs:
                for typ in 'VT':
                    for eps in eps_list:
                        V=Uf(k); Vp=Uf(R@k+q); Vp=Vp.T if typ=='T' else Vp
                        if spec_dist(V,eps*Vp)>1e-7: continue
                        N=twisted_null(Uf,R,q,eps,typ,[k])
                        if not N: continue
                        rj=solve_J(N,False,nstart); ra=solve_J(N,True,nstart)
                        out.append(dict(ik=ik,iR=iR,q_pi=(q/np.pi).astype(int).tolist(),eps=eps,typ=typ,nulldim=len(N),res_real=float(rj[0]),res_anti=float(ra[0])))
    return out
if __name__=='__main__':
    d=3; qs=[np.pi*np.array(q,float) for q in itertools.product([0,1],repeat=d)]
    out=pointwise(Vstar,d,'E12',qs)
    print('pointwise twists with spectral match & nonempty null:',len(out))
    print('hist nulldim',{x:sum(1 for o in out if o['nulldim']==x) for x in set(o['nulldim'] for o in out)})
    print('real J^2=-1 solutions:',[o for o in out if o['res_real']<1e-8][:5], sum(o['res_real']<1e-8 for o in out))
    print('antiunitary UUbar=-1 solutions:',[o for o in out if o['res_anti']<1e-8][:5], sum(o['res_anti']<1e-8 for o in out))
    print('min residuals real/anti:',min(o['res_real'] for o in out),min(o['res_anti'] for o in out))
    json.dump(out,open('<local-path>','w'),default=float)
