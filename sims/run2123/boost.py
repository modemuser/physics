"""Boost test with the measurement done in the comoving frame: record both worldlines in the lab,
Lorentz-transform each to the frame moving at v_cm, interpolate to equal comoving time, then find periapses."""
import numpy as np,sys
from binary import *
def traj(model,m1,m2,vb,a=100.,e=0.3,norb=7,spo=15000):
    m=np.array([m1,m2]);M=m1+m2
    # Lorentz-boosted initial data: rest-frame orbit velocities composed relativistically with vb along x
    x,v=initial(m1,m2,a,e,0.)
    g=1/np.sqrt(1-vb**2)
    v=np.array([[ (vi[0]+vb)/(1+vi[0]*vb), vi[1]/(g*(1+vi[0]*vb))] for vi in v])
    x=x*np.array([1/g,1])          # contracted at lab t=0 (simultaneity offset neglected: O(v*vorb*r) ~ test of the measurement itself)
    T=2*np.pi*np.sqrt(a**3/M)*g;dt=T/spo
    if model=='modem': s=np.concatenate([x.ravel(),modem_p_from_v(x,v,m).ravel()]);f=modem_rhs
    else: s=np.concatenate([x.ravel(),v.ravel()]);f=eih_rhs
    X=np.empty((int(norb*spo),4))
    for i in range(len(X)): s=rk4(f,s,m,dt);X[i]=s[:4]
    t=np.arange(1,len(X)+1)*dt;return t,X
def comoving_adv(t,X,vb):
    g=1/np.sqrt(1-vb**2);tp=[];xp=[]
    for k in (0,1):
        x=X[:,2*k];y=X[:,2*k+1];tp.append(g*(t-vb*x));xp.append((g*(x-vb*t),y))
    tg=np.linspace(max(tp[0][0],tp[1][0]),min(tp[0][-1],tp[1][-1]),len(t))
    rel=np.array([np.interp(tg,tp[1],xp[1][j])-np.interp(tg,tp[0],xp[0][j]) for j in (0,1)])
    r=np.hypot(*rel);ang=np.unwrap(np.arctan2(rel[1],rel[0]));peri=[]
    for i in range(1,len(r)-1):
        if r[i]<r[i-1] and r[i]<=r[i+1]:
            y0,y1,y2=r[i-1],r[i],r[i+1];o=0.5*(y0-y2)/(y0-2*y1+y2);peri.append(ang[i]+o*(ang[i+1]-ang[i-1])/2)
    return np.diff(peri)-2*np.pi
if __name__=="__main__":
    gr=6*np.pi/(100*0.91);model=sys.argv[1];vb=float(sys.argv[2]);q=float(sys.argv[3])
    m1=1/(1+q);m2=1-m1;t,X=traj(model,m1,m2,vb);adv=comoving_adv(t,X,vb)
    print(f"q={q} vboost={vb} {model:5} comoving: adv/orbit={np.mean(adv):.5f} (spread {np.ptp(adv):.1e}, n={len(adv)}) ratio to GR {np.mean(adv)/gr:.4f}",flush=True)
