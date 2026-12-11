"""run1646 part B: E2. Rules R0 (chance = body weight), Ra (chance per arrival = weight * 2 nu/pi), rate rules (marks per tick = f nu, spread by weight)
for a Gaussian body of width sigma (cubes), exact infinite-lattice counts. Writes resB.json"""
import sys, json, time; sys.path.insert(0,'<local-path>')
from lib2 import *
OUT={}
NUS=[0.02,0.1,0.3,0.6,1.0,np.pi/2]
def rate_solve(c,w,mu,q0=None,it=300,tol=1e-12):
    q=np.minimum(w*mu/0.5,1.0) if q0 is None else q0.copy()
    for i in range(it):
        In,d,m,me=c.solve(q)
        Ib=In[c.bi]
        qn=w*mu/Ib
        if qn.max()>1.0: return None
        if np.abs(qn-q).max()<tol*max(1,q.max()): q=qn; break
        q=0.5*q+0.5*qn
    In,d,m,me=c.solve(q)
    return dict(m=float(m),qmax=float(q.max()),dev=float(np.abs(me-w*mu).max()),sumdelta_over_m=float(d.sum()/m))
for sigma in (0.5,1.0,2.0):
    t0=time.time()
    sites,w=gauss_body(sigma) if sigma>=1 else gauss_body(sigma,cut=3.5)
    c=Cluster(sites); R={'N':len(sites),'n_cluster':c.n,'wmax':float(w.max())}
    print('sigma',sigma,'N',len(sites),'cluster',c.n,round(time.time()-t0,1),flush=True)
    In,d,m,me=c.solve(w)
    R['R0']=dict(m=float(m),M_cube=float(12*m/np.pi),qmax=float(w.max()))
    print(' R0 m',m,'M_cube',12*m/np.pi,flush=True)
    R['Ra']={}
    for nu in NUS:
        q=w*min(1.0,2*nu/np.pi)
        In,d,m,me=c.solve(q)
        R['Ra'][f'{nu:.4f}']=dict(m=float(m),M_cube=float(12*m/np.pi),G=float(24*m/np.pi/nu),G_over_2p43=float(24*m/np.pi/nu/(24/np.pi**2)))
    print(' Ra G(nu):',[round(v['G'],4) for v in R['Ra'].values()],flush=True)
    # capacity: largest total rate mu for which q_x = w_x mu/In_x <= 1
    lo,hi=0.0,4.0
    for k in range(22):
        mid=(lo+hi)/2
        ok=rate_solve(c,w,mid)
        if ok is None: hi=mid
        else: lo=mid
    R['mu_max']=lo
    print(' capacity mu_max/T',lo,flush=True)
    R['rate']={}
    for fname,f in (('swap 2/pi',2/np.pi),('beat 1/pi',1/np.pi),('turn 1/(2pi)',1/(2*np.pi)),('energy 1',1.0)):
        row={}
        for nu in NUS:
            mu=f*nu
            if mu>=lo*0.999: row[f'{nu:.4f}']=dict(feasible=False,mu=mu); continue
            r=rate_solve(c,w,mu)
            row[f'{nu:.4f}']=dict(feasible=True,mu=mu,m=r['m'],qmax=r['qmax'],dev=r['dev'],G=float(24*r['m']/np.pi/nu),sd_over_m=r['sumdelta_over_m'])
        R['rate'][fname]=row
        print(' rate',fname,[(k,v.get('feasible'),round(v.get('G',0),4),round(v.get('qmax',0),3)) for k,v in row.items()],flush=True)
    OUT[f'sigma{sigma}']=R
    json.dump(OUT,open('<local-path>','w'),indent=1)
save_cache()
