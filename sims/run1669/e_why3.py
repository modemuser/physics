import numpy as np, json
from scipy.optimize import minimize
rng=np.random.default_rng(1)
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.array([[1,0],[0,-1]],complex)
I2=np.eye(2)
# 4x4 gammas (Euclidean, Hermitian, anticommuting): 5 of them
g=[np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,I2),np.kron(sz,I2)]
def expm_herm(th,G):   # exp(-i th G), G^2=1
    return np.cos(th)*np.eye(G.shape[0])-1j*np.sin(th)*G
gam={2:[sx,sy],3:[sx,sy,sz],4:g[:4]}
def U(d,k):
    M=np.eye(gam[d][0].shape[0],dtype=complex)
    for a in range(d): M=expm_herm(k[a]/2,gam[d][a])@M
    return M
out={}
for d in (2,3,4):
    # isotropy of leading order, and next order anisotropy
    rows=[]
    for kappa in (0.2,0.05):
        ws=[]
        for _ in range(400):
            n=rng.normal(size=d); n/=np.linalg.norm(n)
            ev=np.linalg.eigvals(U(d,kappa*n)); ph=np.angle(ev)
            ws.append(np.max(np.abs(ph))/kappa)
        rows.append((kappa,float(np.min(ws)),float(np.max(ws))))
    # eigenphase pairs
    k=rng.normal(size=d); ph=np.sort(np.angle(np.linalg.eigvals(U(d,k))))
    paired=bool(np.allclose(np.sort(ph),np.sort(-ph),atol=1e-9))
    # unitarity
    un=float(np.max(np.abs(U(d,k)@U(d,k).conj().T-np.eye(U(d,k).shape[0]))))
    # cos omega formula check
    k=rng.normal(size=d)
    c=np.cos(k/2); s=np.sin(k/2)
    ev=np.linalg.eigvals(U(d,k)); cw=np.sort(np.cos(np.angle(ev)))
    out[f'd={d}']=dict(dim=gam[d][0].shape[0],omega_over_k_range=rows,eigenphases_symmetric=paired,unitarity_err=un,cos_omega_values=[float(x) for x in cw])
    print(d,out[f'd={d}'])
# closed forms: d=2: cos w = cx cy ; d=3: cos w = cx cy cz - sx sy sz (per the net) -- check
k=rng.normal(size=2); ev=np.angle(np.linalg.eigvals(U(2,k))); print('d2 check',np.cos(ev[0]),np.cos(k[0]/2)*np.cos(k[1]/2))
k=rng.normal(size=3); ev=np.angle(np.linalg.eigvals(U(3,k))); c=np.cos(k/2); s=np.sin(k/2)
print('d3 check',np.sort(np.cos(ev)),c[0]*c[1]*c[2]-s[0]*s[1]*s[2],c[0]*c[1]*c[2]+s[0]*s[1]*s[2])
# max number of anticommuting units: numerical search
def residual(params,dim,field,d):
    m=dim*dim
    As=[]
    for a in range(d):
        p=params[a*(2*m if field=='C' else m):(a+1)*(2*m if field=='C' else m)]
        A=(p[:m]+1j*p[m:]).reshape(dim,dim) if field=='C' else p.reshape(dim,dim).astype(complex)
        As.append(A)
    r=0
    for a in range(d):
        if field=='C': r+=np.sum(abs(As[a]-As[a].conj().T)**2)+np.sum(abs(As[a]@As[a]-np.eye(dim))**2)
        else: r+=np.sum(abs(As[a]+As[a].T)**2)+np.sum(abs(As[a]@As[a]+np.eye(dim))**2)
        for b in range(a):
            r+=np.sum(abs(As[a]@As[b]+As[b]@As[a])**2)
    return r
srch={}
for field,dim,d in [('R',4,3),('R',4,4),('C',2,3),('C',2,4),('C',4,4),('C',4,5),('C',4,6)]:
    best=1e9
    npar=d*dim*dim*(2 if field=='C' else 1)
    for t in range(6):
        x0=rng.normal(size=npar)*0.5
        r=minimize(residual,x0,args=(dim,field,d),method='L-BFGS-B',options={'maxiter':3000})
        best=min(best,r.fun)
        if best<1e-12: break
    srch[f'{field}{dim}x{dim},{d} units']=float(best)
    print(field,dim,d,best)
out['anticommuting_unit_search_min_residual']=srch
json.dump(out,open('results_e.json','w'),indent=1)
