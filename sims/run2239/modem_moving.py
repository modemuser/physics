"""run2239 modem_moving.py: a moving body as a STEADY source of the scattering walk's amounts, the field read as
the running sum phi(t) = sum_{t'<=t} u(t') of the place total (the accumulated angle).
Exact identity (from 2237's link identity summed over time): phi = psi - C/2, C(x,t) = sum_{t'<=t} s(x,t') the
injection accumulated at each place, and psi(t+1) + psi(t-1) = 2 mean_8 psi(t) + (s(t+1) + s(t))/2: the
place-level wave rule of run 2237 with the source taken half a tick on and halved.
(1) checks phi_link = psi - C/2 on a small box with the link-level walk and a moving Gaussian source;
(2) on 256^3 (doubled coords) at beta = 0.3 along z and along a body diagonal, sigma = 2: phi at single places ahead,
behind, beside, and behind on and off the body's tube, against the static field; the trail -C/2."""
import numpy as np, json, sys, time
sig=[(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
neg=[sig.index((-s[0],-s[1],-s[2])) for s in sig]
def mean8(f):
    g=np.roll(f,1,0); g+=np.roll(f,-1,0); g*=0.5
    h=np.roll(g,1,1); h+=np.roll(g,-1,1); h*=0.5
    g=np.roll(h,1,2); g+=np.roll(h,-1,2); g*=0.5
    return g
def gsrc(N,t,beta,sigma,e,TEND,TR=24,dtype=np.float64):
    c=N//2; xs=e*beta*(t-TEND); W=int(np.ceil(6*sigma)); loc=np.arange(-W,W+1); ic=np.round(xs).astype(int)
    LX,LY,LZ=np.meshgrid(loc+ic[0],loc+ic[1],loc+ic[2],indexing='ij')
    amp=1.0 if t>=TR else np.sin(0.5*np.pi*max(t,0)/TR)**2
    v=(amp*np.exp(-((LX-xs[0])**2+(LY-xs[1])**2+(LZ-xs[2])**2)/(2*sigma*sigma))).astype(dtype)
    sl=(slice(c+ic[0]-W,c+ic[0]+W+1),slice(c+ic[1]-W,c+ic[1]+W+1),slice(c+ic[2]-W,c+ic[2]+W+1))
    return sl,v
def check_identity():
    N=64; TEND=30; beta=0.37; sigma=1.5; e=np.array([0.2,0.3,1.0]); e/=np.linalg.norm(e)
    a=np.zeros((8,N,N,N)); phi=np.zeros((N,N,N)); C=np.zeros((N,N,N))
    def S(t):
        s=np.zeros((N,N,N)); sl,v=gsrc(N,t,beta,sigma,e,TEND); s[sl]+=v; return s
    psi0=np.zeros((N,N,N)); psi1=S(0)/2      # psi(-1) = 0, psi(0) = s(0)/2
    err=0.0
    for t in range(TEND):
        u=a.sum(0); s=S(t); phi+=u; C+=s
        err=max(err,np.abs(phi-(psi1-C/2)).max())      # phi(t) = psi(t) - C(t)/2, C(t) including s(t)
        out=np.stack([u/4-a[neg[j]]+s/8 for j in range(8)])
        a=np.stack([np.roll(out[j],shift=sig[j],axis=(0,1,2)) for j in range(8)])
        psi2=2*mean8(psi1)-psi0+(S(t+1)+s)/2; psi0,psi1=psi1,psi2
    print('(1) max |phi_link - (psi - C/2)| over 30 ticks, moving source, 64^3:',err,flush=True)
    return err
def run(beta,sigma,dirn,N=256,TEND=110,centre=0.5):
    # centre = 0.5: positions shifted so that the psi source (s(t)+s(t+1))/2 is centred on the origin at the read
    t0=time.time(); c=N//2; TC=TEND+centre
    e=np.array([0,0,1.0]) if dirn=='axis' else np.ones(3)/np.sqrt(3)
    p0=np.zeros((N,N,N),np.float32); p1=np.zeros_like(p0); C=np.zeros_like(p0)
    for t in range(TEND):            # psi(t+1) = 2 mean8 psi(t) - psi(t-1) + (s(t) + s(t+1))/2; s(0) = 0 (ramp)
        sl,v=gsrc(N,t,beta,sigma,e,TC,dtype=np.float32); sl1,v1=gsrc(N,t+1,beta,sigma,e,TC,dtype=np.float32)
        p2=mean8(p1); p2*=2; p2-=p0
        p2[sl]+=0.5*v; p2[sl1]+=0.5*v1
        C[sl]+=v
        p0,p1=p1,p2
    sl,v=gsrc(N,TEND,beta,sigma,e,TC,dtype=np.float32); C[sl]+=v
    phi=p1-C/2                       # phi(TEND) = psi(TEND) - C(TEND)/2
    print(f'  run beta={beta} {dirn}: {time.time()-t0:.1f}s',flush=True)
    return phi,C
if __name__=='__main__':
    res={'identity_err':check_identity()}
    if len(sys.argv)>1 and sys.argv[1]=='only1': sys.exit()
    OFF={'axis':{'ahead':[(0,0,d) for d in (8,12,16)],'behind_on_tube':[(0,0,-d) for d in (8,12,16)],
                 'beside':[(d,0,0) for d in (8,12,16)],'behind_off_tube':[(8,0,-d) for d in (8,12,16)],'ahead_off_tube':[(8,0,d) for d in (8,12,16)]},
         'diag':{'ahead':[(d,d,d) for d in (4,6,8)],'behind_on_tube':[(-d,-d,-d) for d in (4,6,8)],
                 'beside':[(d,-d,0) for d in (6,8,10)],'behind_off_tube':[(d-6,-d-6,-d+12) for d in (4,6,8)]}}
    sys.path.insert(0,'<local-path>'); import wave3d
    out={}
    for dirn in ('axis','diag'):
        st,Cs=run(0.0,2.0,dirn); mv,Cm=run(0.3,2.0,dirn)
        c=128; rows=[]
        for name,lst in OFF[dirn].items():
            for o in lst:
                ix=(c+o[0],c+o[1],c+o[2])
                r=dict(where=name,off=o,phi0=float(st[ix]),phiV=float(mv[ix]),trail=float(-Cm[ix]/2),ratio=float(mv[ix]/st[ix]),ratio_far=float((mv[ix]+Cm[ix]/2)/(st[ix]+Cs[ix]/2)),cont=float(wave3d.cont(o,0.3,2.0,dirn)/wave3d.cont(o,0.0,2.0,dirn)))
                rows.append(r)
                print(f"  {dirn} {name:16s} off {o}: phi0 {r['phi0']:+.5f} phiV {r['phiV']:+.5f} trail -C/2 {r['trail']:+.3e} ratio {r['ratio']:.5f} ratio of far parts {r['ratio_far']:.5f} continuum boosted {r['cont']:.5f} rem {r['ratio_far']-r['cont']:+.1e}",flush=True)
        out[dirn]=rows
    res['runs']=out
    json.dump(res,open('<local-path>','w'),indent=1)
