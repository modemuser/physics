import sys; sys.path.insert(0,'<local-path>')
from search import *
d=3
# (a) special-k sweep: which k have all real-eigenvalue multiplicities even?
res=[]
grid=[0,np.pi/2,np.pi,3*np.pi/2,2*np.pi]
for k in itertools.product(grid,repeat=3):
    r=fixed_k_commutant(Vstar,np.array(k))
    mult={a:m for a,m in r['real_eigs']}
    res.append((k,r['real_eigs'],r['commutant_dim'],all(m%2==0 for _,m in r['real_eigs'])))
ev=[x for x in res if x[3]]
print('grid points',len(res),'with all real multiplicities even',len(ev)); print(ev[:10])
# also lines k=(t,t,t), (t,0,0), (t,t,0)
for name,dirv in [('x',(1,0,0)),('xx',(1,1,0)),('xxx',(1,1,1)),('xy2',(1,2,0)),('xyz',(1,2,3))]:
    bad=[]
    for t in np.linspace(0,4*np.pi,401):
        r=fixed_k_commutant(Vstar,t*np.array(dirv,float))
        if all(m%2==0 for _,m in r['real_eigs']): bad.append(round(t,4))
    print(name,'t with even real multiplicities:',bad[:20])
# (b) the twisted solutions found
qs=[np.pi*np.array(q,float) for q in itertools.product([0,1],repeat=d)]
Rs=hyperoct(d); ks=[rng.uniform(-1.5,1.5,d) for _ in range(6)]
kA=rng.uniform(-1.2,1.2,d)
for iR,R in enumerate(Rs):
  for q in qs:
    for typ in 'VT':
      for eps in (1,-1):
        if spec_dist(Vstar(kA),eps*(Vstar(R@kA+q).T if typ=='T' else Vstar(R@kA+q)))>1e-7: continue
        N=twisted_null(Vstar,R,q,eps,typ,ks)
        if not N: continue
        J=N[0]; J=J/np.sqrt(np.trace(J.T@J)/8)
        J2=J@J; sc=np.trace(J2)/8
        print('R=%s q/pi=%s eps=%d typ=%s null=%d  J^2=%.4f*1? %s  orth? %s  det R=%d trR=%d'%(
          (R.argmax(1).tolist(),np.sign(R.sum(1)).astype(int).tolist()),(q/np.pi).astype(int).tolist(),eps,typ,len(N),sc,bool(np.allclose(J2,sc*np.eye(8),atol=1e-8)),bool(np.allclose(J@J.T,np.eye(8),atol=1e-8)),round(np.linalg.det(R)),round(np.trace(R))))
