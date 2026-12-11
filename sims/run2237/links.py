"""run2237 links.py: the scattering walk S8 = J/4 - 1 on LINEAR amounts on the BCC net (doubled coordinates,
full grid = four translates of the net, each evolving alone), eight directed links per place.
Checks: (a) the place total obeys u(t+1)+u(t-1) = 2 mean_8 u(t) + mean_8 s(t) - s(t-1) exactly;
(b) the link identity a_b(t+1) - a_b(t-1) = (u(x-b,t) - u(x,t-1))/4 + (s(x-b,t) - s(x,t-1))/8;
(c) a steady injection (count conserved) gives no static 1/r: a shell; an injection growing linearly
in time gives a static 1/r inside the light cone, with link amounts growing linearly (CRY-567 A)."""
import numpy as np, json
N=96; T=40
sig=[(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
def shift(f,d):   # f(x - d)
    return np.roll(f,shift=d,axis=(0,1,2))
def mean8(f):
    g=0.5*(np.roll(f,1,0)+np.roll(f,-1,0)); g=0.5*(np.roll(g,1,1)+np.roll(g,-1,1)); return 0.5*(np.roll(g,1,2)+np.roll(g,-1,2))
idx=np.arange(N)-N//2
X,Y,Z=np.meshgrid(idx,idx,idx,indexing='ij')
R=np.sqrt(X**2+Y**2+Z**2)
c0=(N//2,N//2,N//2)
def run(mode):
    a=np.zeros((8,N,N,N))  # a[j](x): arrived at x moving along sig[j]
    neg=[sig.index((-s[0],-s[1],-s[2])) for s in sig]
    us=[];ss=[];alog=[]
    for t in range(T+1):
        u=a.sum(0)
        s=np.zeros((N,N,N)); 
        amp = 1.0 if mode=='steady' else float(t+1)
        s[c0]=amp
        us.append(u.copy()); ss.append(s.copy()); alog.append(a[:,c0[0]+6,c0[1],c0[2]].copy())
        out=np.empty_like(a)
        for j in range(8):
            out[j]=u/4-a[neg[j]]+s/8
        a=np.stack([shift(out[j],sig[j]) for j in range(8)])
        if t==T-1: a_prev=None
    return us,ss,alog
res={}
for mode in ('steady','growing'):
    us,ss,alog=run(mode)
    # (a) leapfrog identity
    errs=[]
    for t in range(1,T):
        lhs=us[t+1]+us[t-1]; rhs=2*mean8(us[t])+mean8(ss[t])-ss[t-1]
        errs.append(np.abs(lhs-rhs).max())
    # radial profile at t = T, inside the light cone (c = 1 doubled unit per tick)
    u=us[T]
    prof={}
    for rr in (4,6,8,12,16,20,24,30,36,40):
        sel=(np.abs(R-rr)<0.5)
        prof[rr]=float(u[sel].mean()) if sel.any() else None
    total=[float(x.sum()) for x in us[::10]]
    res[mode]=dict(max_leapfrog_identity_error=float(max(errs)),profile_t40=prof,total_every10=total,
                   link_amounts_at_place_6_0_0=[float(np.abs(x).max()) for x in alog[::10]])
    print(mode, 'leapfrog identity max err', max(errs))
    print('  profile u(r) at t=40 (r doubled units):', {k:(round(v,6) if v is not None else None) for k,v in prof.items()})
    print('  r*u(r):', {k:(round(k*v,4) if v is not None else None) for k,v in prof.items()})
    print('  total sum u every 10 ticks:', total)
    print('  max |link amount| at place (6,0,0) every 10 ticks:', res[mode]['link_amounts_at_place_6_0_0'])
json.dump(res,open('<local-path>','w'),indent=1)

# (b) the link identity, checked on a small box with a moving, switched-on source (all four translates)
def check_link_identity():
    n=32; T=20
    a=np.zeros((8,n,n,n)); neg=[sig.index((-s[0],-s[1],-s[2])) for s in sig]
    rng=np.random.default_rng(1)
    us=[];ss=[];As=[]
    for t in range(T):
        u=a.sum(0); s=np.zeros((n,n,n)); s[n//2,n//2,(n//2+t//3)%n]=1.0+0.1*t; s+=0.01*rng.standard_normal((n,n,n))
        us.append(u);ss.append(s);As.append(a.copy())
        out=np.stack([u/4-a[neg[j]]+s/8 for j in range(8)])
        a=np.stack([np.roll(out[j],shift=sig[j],axis=(0,1,2)) for j in range(8)])
    err=0
    for t in range(1,T-1):
        for j in range(8):
            lhs=As[t+1][j]-As[t-1][j]
            rhs=(np.roll(us[t],shift=sig[j],axis=(0,1,2))-us[t-1])/4+(np.roll(ss[t],shift=sig[j],axis=(0,1,2))-ss[t-1])/8
            err=max(err,np.abs(lhs-rhs).max())
    print('(b) link identity a_b(t+1)-a_b(t-1) = (u(x-b,t)-u(x,t-1))/4 + (s(x-b,t)-s(x,t-1))/8: max err',err)
if __name__=='__main__':
    check_link_identity()
