import json,sys,numpy as np
from lib58 import band_phase
which=sys.argv[1]; qB=float(sys.argv[2]); tg=sys.argv[3] if len(sys.argv)>3 else ''; r=json.load(open(f'results3_{which}_B{qB}{tg}.json'))
t=np.array(r['t'],float); x=np.array(r['x']); S=np.array(r['S']); km=np.array(r['k0_modes']); w=np.array(r['k0_w']); w/=w.sum()
# semiclassical ensemble: positions ~ N(0,s^2), canonical k ~ w ; kin = k - qA(x); A=(B/2)(-y,x,0)
rng=np.random.default_rng(0); Ns=3000; s=r['s']
idx=rng.choice(len(km),Ns,p=w); kc=km[idx]+ rng.uniform(-1,1,(Ns,3))*0  # grid modes
pos0=rng.normal(0,s,(Ns,3))
A=lambda p: np.stack([-qB/2*p[:,1],qB/2*p[:,0],np.zeros(len(p))],1)
def vel(kin,h=1e-5):
    g=np.zeros_like(kin)
    for a in range(3):
        d=np.zeros(3);d[a]=h; g[:,a]=-(band_phase(kin+d,which)-band_phase(kin-d,which))/(2*h)
    return g
def run(kin0,pos0,qB,dt=0.5,T=t[-1]):
    # semiclassical: kin_dot = q v x B + (E=0): kdot = qB*(v_y,-v_x,0)  (kinetic momentum)
    kin=kin0.copy(); pos=pos0.copy(); out=[(0.0,pos.mean(0),kin.mean(0))]
    nst=int(round(T/dt))
    for i in range(1,nst+1):
        def f(kin): 
            v=vel(kin); return v, qB*np.stack([v[:,1],-v[:,0],np.zeros(len(v))],1)
        v1,k1=f(kin); v2,k2=f(kin+0.5*dt*k1); v3,k3=f(kin+0.5*dt*k2); v4,k4=f(kin+dt*k3)
        pos=pos+dt/6*(v1+2*v2+2*v3+v4); kin=kin+dt/6*(k1+2*k2+2*k3+k4)
        if i%int(round(2/dt))==0: out.append((i*dt,pos.mean(0),kin.mean(0)))
    return out
kin0=kc-A(pos0)
ens=run(kin0,pos0,qB)
# single k0 law (point particle at kin=k0)
k0=np.array(r['k0']); one=run(k0[None].repeat(1,0),np.zeros((1,3)),qB)
xe=np.array([o[1] for o in ens]); x1=np.array([o[1] for o in one])
print(which,qB,'centroid at t=',t[[8,16,24,32]],'\n meas x,y:',x[[8,16,24,32]][:,:2].round(2).tolist(),'\n ens  x,y:',xe[[8,16,24,32]][:,:2].round(2).tolist(),'\n point x,y:',x1[[8,16,24,32]][:,:2].round(2).tolist())
print(' max |meas-ens| (xy)',np.abs(x[:,:2]-xe[:,:2]).max().round(3),' max|meas-point|',np.abs(x[:,:2]-x1[:,:2]).max().round(3))
# orbit frequency: velocity direction of the centroid
vv=np.diff(x[:,:2],axis=0); ang=np.unwrap(np.arctan2(vv[:,1],vv[:,0])); tt=0.5*(t[1:]+t[:-1])
Om=np.polyfit(tt,ang,1)[0]
vv2=np.diff(xe[:,:2],axis=0); ang2=np.unwrap(np.arctan2(vv2[:,1],vv2[:,0])); Om2=np.polyfit(tt,ang2,1)[0]
vv3=np.diff(x1[:,:2],axis=0); ang3=np.unwrap(np.arctan2(vv3[:,1],vv3[:,0])); Om3=np.polyfit(tt,ang3,1)[0]
om=band_phase(k0[None],which)[0]; kk=np.linalg.norm(k0)
print(' Omega measured (rad/tick, sign = clockwise negative):',Om,' ensemble law',Om2,' point law',Om3,' naive q B c^2/omega =',-qB*0.25/om,' with c|k|:',-qB*0.25/(0.5*kk))
# radius of the centroid circle
c=np.array([x[:,0].mean(),x[:,1].mean()])
print(' centroid path range x',x[:,0].min().round(2),x[:,0].max().round(2),'y',x[:,1].min().round(2),x[:,1].max().round(2))
# helicity: <S> and its angle against the ensemble mean kinetic momentum direction
kmean=np.array([o[2] for o in ens]); khat=kmean/np.linalg.norm(kmean,axis=1)[:,None]
Sn=np.linalg.norm(S,axis=1); cosang=(S*khat).sum(1)/Sn
print(' |<S>| t=0..:',Sn[[0,8,16,24,32]].round(4).tolist(),' <S>.khat/|<S>| :',cosang[[0,8,16,24,32]].round(4).tolist(), ' <S>.khat:',((S*khat).sum(1))[[0,8,16,24,32]].round(4).tolist())
print(' norm drift',max(abs(np.array(r['norm'])-1)))
