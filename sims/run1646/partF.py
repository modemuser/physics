"""run1646 part F: far field of the live walk body. Time-averaged bounce marks m_x (partD, sigma=2, T=40) as a RATE per place, exact counts with q_x = m_x/In_x, probe U = 2 - 4 In along axes.
M(measured) from U r at r = 10, 20, 40 cubes, against Gauss 12 m/pi. Writes resF.json"""
import sys, json, time; sys.path.insert(0,'<local-path>')
from lib2 import *
OD='<local-path>'
EPS=np.array([(1,1,1),(1,-1,-1),(-1,1,-1)]); L=64
g=np.indices((L,L,L)); g=np.where(g>L//2,g-L,g)
dbl=(g[0][...,None]*EPS[0]+g[1][...,None]*EPS[1]+g[2][...,None]*EPS[2])
OUT={}
for nu in (0.3,0.8):
    mb=np.load(OD+f'mbar_s2.0_nu{nu:.4f}.npy').astype(float)
    mtot=mb.sum(); flat=mb.ravel(); order=np.argsort(-flat); cs=np.cumsum(flat[order])/mtot
    k=int(np.searchsorted(cs,0.995))+1
    sel=order[:k]
    P=dbl.reshape(-1,3)[sel]; mx=flat[sel]
    # fold torus images? packet < L/2 extent: positions as given
    sites=[tuple(int(v) for v in p) for p in P]
    t0=time.time(); c=Cluster(sites); print('nu',nu,'places',k,'captured',cs[k-1],'cluster',c.n,round(time.time()-t0,1),flush=True)
    mu=mx*(mtot/mx.sum())     # renormalise to the full total
    q=np.minimum(mu/0.5,1.0)
    for it in range(100):
        In,d,m,me=c.solve(q); qn=mu/In[c.bi]
        if np.abs(qn-q).max()<1e-12: q=qn; break
        q=0.5*q+0.5*qn
    In,d,m,me=c.solve(q)
    res=dict(places=k,captured=float(cs[k-1]),m_target=float(mtot),m_solved=float(m),qmax=float(q.max()),sumdelta_over_m=float(d.sum()/m),M_gauss_cube=float(12*mtot/np.pi))
    pr={}
    for r in (10,20,40):
        for name,vec in (('axis',(2*r,0,0)),('diag',(2*r,2*r,2*r) if False else (r,r,r) if r%2==0 else (r+1,r+1,r+1))):
            Ix=c.field_at(vec,d); U=2-4*Ix; rr=np.linalg.norm(vec)/2
            pr[f'{name}_r{rr:.1f}']=dict(U=float(U),Ur=float(U*rr),ratio_to_gauss=float(U*rr/(12*mtot/np.pi)))
    res['probes']=pr; res['G_axis_steps2']=float(2*12*mtot/np.pi/nu)
    OUT[f'nu{nu}']=res; print(json.dumps(res,indent=0)[:900],flush=True)
    json.dump(OUT,open(OD+'resF.json','w'),indent=1)
save_cache()
