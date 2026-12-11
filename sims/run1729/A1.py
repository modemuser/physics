from lib import *
import json
C=sp.Matrix(C8); Ci=C.inv()
# E8 day
F8,G8,T8=bip(C8)
th=sp.Matrix(TH)
rho=[th]
for _ in range(29): rho.append(T8*rho[-1])
rhoset={tuple(r):j for j,r in enumerate(rho)}
rhoset.update({tuple(-r):j+30 for j,r in enumerate(rho)})
out={}
for N in range(9,41):
    q=N-8; CN=cartan_N(N); _,_,T=bip(CN)
    # check n_i orth to E8 and norms
    CNm=sp.Matrix(CN)
    ns=[sp.Matrix(link_vec(i,N)) for i in range(1,q+1)]
    ok=all(all(x==0 for x in list((sp.Matrix(link_vec(i,N)).T*CNm)[0,:8])) for i in range(1,q+1))
    # shadow functionals: L (q x 8): a -> link coeffs of T a
    L=sp.zeros(q,8); 
    for j in range(8):
        v=list(T[:,j]); e,a=decompose(v,N)
        for i in range(q): L[i,j]=a[i]
    S=(Ci*L.T)   # column i = s_i in simple-root coords (functional a -> a^T C s_i)
    shadows=[tuple(S[:,i]) for i in range(q)]
    def idx(s):
        return rhoset.get(tuple(s))
    sh_idx=[idx(s) for s in shadows]
    # E8 part of T n_i
    En=[]
    for i in range(q):
        v=list(T*ns[i]); e,a=decompose(v,N); En.append(tuple(e))
    en_idx=[idx(s) for s in En]
    out[N]=dict(orth=ok,shadow_idx=sh_idx,En_idx=en_idx,shadows=[list(map(int,s)) if all(x==int(x) for x in s) else [str(x) for x in s] for s in shadows[:3]])
    print(N,q,ok,'shadow idx(rho_j or j+30=-rho_j):',sh_idx,'| E8 part of T n_i:',en_idx,flush=True)
json.dump(out,open('A1.json','w'),default=str)
