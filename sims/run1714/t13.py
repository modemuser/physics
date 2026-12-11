from lib14 import *
import json
rng=np.random.default_rng(13); one=np.array([1.,0,0,0]); out={}
# neat form for n = y (frame 1): sin2w + 2 c_x c_z sin(k_y/2 - w) = (1/2) sin k_y (cos k_x + cos k_z)  (holds for the complex roots)
mx=0
for t in range(300):
    k=rng.uniform(-6,6,3); c=np.cos(k/2)
    ph=phases(tick(k,coin(np.array([0,1.,0]),u=one)))
    f=lambda w: np.sin(2*w)+2*c[0]*c[2]*np.sin(k[1]/2-w)-0.5*np.sin(k[1])*(np.cos(k[0])+np.cos(k[2]))
    mx=max(mx,max(np.minimum(abs(f(ph)),abs(f(-ph)))))
out["n=y neat form residual (each phase satisfies f(w)=0 or f(-w)=0)"]=mx
# max group speed over random k via Hellmann-Feynman, V* vs V'_n
def vmax(S,nk=4000):
    best=0; h=1e-6
    for t in range(nk):
        k=rng.uniform(-np.pi,np.pi,3); V=tick(k,S); w,Z=np.linalg.eig(V)
        # skip near-degenerate
        d=np.abs(w[:,None]-w[None,:])+np.eye(8)*9
        for a in range(3):
            e=np.zeros(3); e[a]=h; dV=(tick(k+e,S)-tick(k-e,S))/(2*h)
            for i in range(8):
                if d[i].min()<1e-3: continue
                v=Z[:,i]/np.linalg.norm(Z[:,i]); 
                # left eigenvector = right for unitary normal matrix
                vel=(np.conj(w[i])*np.vdot(v,dV@v)).imag
                best=max(best,abs(vel))
    return best
out['max |group velocity component| V* (4000 k, nondegenerate bands)']=vmax(coin(None,u=one),1500)
out["max |group velocity component| V'_y"]=vmax(coin(np.array([0,1.,0]),u=one),1500)
json.dump(out,open('t13_results.json','w'),indent=1,default=float)
for a,b in out.items(): print(a,':',b)
