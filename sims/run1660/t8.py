import sys, json; sys.path.insert(0,'<local-path>')
from t6 import *
m0=0.25; k0=0.8; N=4096; d=400.0
a=N//2; b=a+int(2*d); xg=np.arange(N)/2.0
mx=np.where((np.arange(N)>=a)&(np.arange(N)<b),0.0,m0)
rng=np.random.default_rng(11)
v0=rng.normal(size=16)+1j*rng.normal(size=16)
psi=make_packet(N,(N//4)/2.0,k0,40,m0,v0=v0)
res={}
snapT=[1500,1700,1900]
for t in range(1901):
    if t in snapT:
        dens=lambda p:(abs(p)**2).sum(0)
        rl=dens(psi[:8]); rr=dens(psi[8:])
        ins=slice(a,b)
        wl=rl[ins].sum(); wr=rr[ins].sum()
        cl=(rl[ins]*xg[ins]).sum()/wl; cr=(rr[ins]*xg[ins]).sum()/wr
        sl_=np.sqrt((rl[ins]*(xg[ins]-cl)**2).sum()/wl); sr_=np.sqrt((rr[ins]*(xg[ins]-cr)**2).sum()/wr)
        res[t]=dict(wL=float(wl),wR=float(wr),cL=float(cl),cR=float(cr),sL=float(sl_),sR=float(sr_),inside=float(wl+wr))
        print(t,res[t],flush=True)
    psi=tick16(psi,mx)
vL=(res[1900]['cL']-res[1500]['cL'])/400; vR=(res[1900]['cR']-res[1500]['cR'])/400
print('velocities in slab L,R:',vL,vR,'(c=0.5)')
json.dump(dict(res=res,vL=vL,vR=vR),open('t8.json','w'))
