"""run2237 wave3d.py: the wave rule (the place total of the scattering walk S8 on linear amounts),
u(t+1) = 2 mean_8 u(t) - u(t-1) + s(t), on the BCC net in 3D (doubled coordinates: cube side 2, light c = 1
doubled unit per tick; mean_8 separable). Source: a Gaussian of width sigma moving at beta along an axis or a
body diagonal, switched on by a sin^2 ramp. At t_end the source centre sits on the place at the origin; the field
is read at single places at fixed offsets and compared, as the ratio u_beta/u_0 at the same place, with the
continuum boosted rest field gamma*Phi(x_perp, gamma x_par) / Phi(x). Absolute static values against the
continuum Coulomb field of the same Gaussian are reported too (the static lattice remainder, CRY-826).
One process; float32; about 0.6 GB peak at N = 256."""
import numpy as np, json, sys, time
from scipy.integrate import quad
N=256; TR=24; TEND=110
OUT='<local-path>'
def mean8(f):
    g=np.roll(f,1,0); g+=np.roll(f,-1,0); g*=0.5
    h=np.roll(g,1,1); h+=np.roll(g,-1,1); h*=0.5
    g=np.roll(h,1,2); g+=np.roll(h,-1,2); g*=0.5
    return g
def ramp(t): return 1.0 if t>=TR else np.sin(0.5*np.pi*t/TR)**2
OFFS={'axis':{'ahead':[(0,0,d) for d in (8,12,16)],'behind':[(0,0,-d) for d in (8,12,16)],
              'beside':[(d,0,0) for d in (8,12,16)],'beside_y':[(0,d,0) for d in (8,12,16)],
              'ahead45':[(d,0,d) for d in (6,8,12)],'behind45':[(d,0,-d) for d in (6,8,12)]},
      'diag':{'ahead':[(d,d,d) for d in (4,6,8)],'behind':[(-d,-d,-d) for d in (4,6,8)],
              'beside':[(d,-d,0) for d in (6,8,10)],'beside2':[(d,0,-d) for d in (6,8,10)]}}
def vdir(dirn):
    return np.array([0,0,1.0]) if dirn=='axis' else np.ones(3)/np.sqrt(3)
def Phi(y,sigs):   # Coulomb potential of a unit normalised anisotropic Gaussian, 1/(4 pi r) kernel
    f=lambda t: np.prod([(1+2*s*s*t*t)**-0.5*np.exp(-yy*yy*t*t/(1+2*s*s*t*t)) for yy,s in zip(y,sigs)])
    v,_=quad(f,0,np.inf,limit=400,epsabs=1e-14,epsrel=1e-11)
    return v*(2/np.sqrt(np.pi))/(4*np.pi)
def cont(off,beta,sigma,dirn):
    e=vdir(dirn); x=np.array(off,float); xp=x@e; xperp=x-xp*e
    g=1/np.sqrt(1-beta**2)
    # basis: e1, e2 perpendicular, e
    a=np.array([1.0,0,0]) if abs(e[0])<0.9 else np.array([0,1.0,0])
    e1=a-(a@e)*e; e1/=np.linalg.norm(e1); e2=np.cross(e,e1)
    y=(xperp@e1, xperp@e2, g*xp)
    return g*Phi(y,(sigma,sigma,g*sigma))
def run(beta,sigma,dirn):
    t0=time.time()
    c=N//2
    e=vdir(dirn)
    u0=np.zeros((N,N,N),np.float32); u1=np.zeros_like(u0)
    W=int(np.ceil(6*sigma))
    loc=np.arange(-W,W+1)
    for t in range(TEND):
        # source position at tick t (continuous); at t = TEND - 1 ... we read u at TEND, written by s(TEND-1)
        xs=e*beta*(t-TEND)          # centre at the origin at t = TEND
        ic=np.round(xs).astype(int)
        LX,LY,LZ=np.meshgrid(loc+ic[0],loc+ic[1],loc+ic[2],indexing='ij')
        d2=(LX-xs[0])**2+(LY-xs[1])**2+(LZ-xs[2])**2
        s=(ramp(t)*np.exp(-d2/(2*sigma*sigma))).astype(np.float32)
        u2=mean8(u1); u2*=2; u2-=u0
        sl=(slice(c+ic[0]-W,c+ic[0]+W+1),slice(c+ic[1]-W,c+ic[1]+W+1),slice(c+ic[2]-W,c+ic[2]+W+1))
        u2[sl]+=s
        u0,u1=u1,u2
    u=u1; uprev=u0
    rec={}
    for name,lst in OFFS[dirn].items():
        rec[name]=[dict(off=o,u=float(u[c+o[0],c+o[1],c+o[2]])) for o in lst]
    # source normalisation per coset: weight sum over the coset of the origin at the last tick
    print(f'  run beta={beta} sigma={sigma} {dirn}: {time.time()-t0:.1f}s',flush=True)
    return rec
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='settle':
        out={}
        for te in (110,160):
            TEND=te; globals()['TEND']=te
            for dirn in ('axis','diag'):
                a=run(0.3,2.0,dirn); out[f'{dirn}_{te}']=a
        for dirn in ('axis','diag'):
            for name in out[f'{dirn}_110']:
                for x,y in zip(out[f'{dirn}_110'][name],out[f'{dirn}_160'][name]):
                    print(f'settle {dirn} {name:9s} off {x["off"]}: u(110) {x["u"]:.6f} u(160) {y["u"]:.6f} rel diff {(x["u"]-y["u"])/y["u"]:+.1e}')
        sys.exit()
    sigmas=[1.5,2.0,3.0]; betas=[0.1,0.2,0.3]
    results={'N':N,'TR':TR,'TEND':TEND,'runs':[]}
    for sg in sigmas:
        st=run(0.0,sg,'axis')     # static: same for both directions
        results['runs'].append(dict(beta=0.0,sigma=sg,dirn='static',rec=st))
        for dirn in (['axis','diag'] if sg>=2.0 else ['axis']):
            # static values at the diag offsets: run once more cheaply? the static field is the same function; read it from a static run
            stD=st if dirn=='axis' else run(0.0,sg,'diag')
            for b in betas:
                mv=run(b,sg,dirn)
                rows=[]
                for name in mv:
                    for m0,m1 in zip(stD[name],mv[name]):
                        o=m1['off']; r=float(np.linalg.norm(o))
                        cb=cont(o,b,sg,dirn); c0=cont(o,0.0,sg,dirn)
                        rows.append(dict(where=name,off=o,r=r,u0=m0['u'],ub=m1['u'],ratio_lat=m1['u']/m0['u'],
                                         ratio_cont=cb/c0,remainder=m1['u']/m0['u']-cb/c0,
                                         static_lat_over_cont=m0['u']/((2*np.pi*sg*sg)**1.5*c0)))
                results['runs'].append(dict(beta=b,sigma=sg,dirn=dirn,rows=rows))
                for rw in rows:
                    print(f"   {dirn} b={b} s={sg} {rw['where']:9s} r={rw['r']:5.2f} ratio lat {rw['ratio_lat']:.5f} cont {rw['ratio_cont']:.5f} rem {rw['remainder']:+.2e} static lat/cont {rw['static_lat_over_cont']:.5f}",flush=True)
                json.dump(results,open(OUT,'w'),indent=1)
    json.dump(results,open(OUT,'w'),indent=1)
    print('done')
