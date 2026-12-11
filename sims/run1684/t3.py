import os; os.chdir('<local-path>')
import os; os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
def run(N,m0,wid,tag):
    x=np.arange(N); xa,xb=N//4,3*N//4
    if wid==0: mx=np.where((x>=xa)&(x<xb),-m0,m0).astype(float)
    else: mx=m0*np.tanh((x-xa)/wid)*np.tanh(-(x-xb)/wid)*-1.0*-1.0  # placeholder
    if wid>0:
        mx=m0*(1+np.tanh((x-xa+0.5)/wid)*(-1)-np.tanh(-(x-xb+0.5)/wid)*(-1)*(-1))  # overwritten below
        mx=m0*(-np.tanh((x-xa+0.5)/wid)*np.tanh((xb-x-0.5)/wid))   # +m0 outside, -m0 inside
        mx=np.where(np.abs(mx)>=0,mx,mx)
        # make outside +m0: tanh*tanh -> +1 inside, so mx=-m0 inside, and outside tanh(neg)*tanh(pos)=-1 or ... fix:
        s=np.tanh((x-xa+0.5)/wid)-np.tanh((x-xb+0.5)/wid)   # -1 .. +1 : +2? use
        mx=m0*(1-s)    # s=0 outside -> m0 ; s=2 inside(max) -> -m0 ; but then tanh diff: inside =2
    U=build_U(N,mx).toarray()
    Tt,Zt=sl.schur(U,output='complex'); eps=-np.angle(np.diag(Tt))
    # tolerance for zero modes
    zero=abs(eps)<1e-7
    neg=eps<-1e-7; pos=eps>1e-7
    r=dict(N=N,m0=m0,wid=wid,n_zero=int(zero.sum()),n_neg=int(neg.sum()),n_pos=int(pos.sum()),spectrum_symmetric=float(np.abs(np.sort(eps)+np.sort(eps)[::-1]).max()))
    dens=lambda Zs: (np.abs(Zs)**2).reshape(16,N,-1).sum(0)   # site x state
    Dn=dens(Zt[:,neg]).sum(1); Dp=dens(Zt[:,pos]).sum(1); D0=dens(Zt[:,zero]).sum(1)
    asym=0.5*(Dn-Dp)    # ½(sum_{<0}-sum_{>0})
    r['max|asym density|']=float(abs(asym).max())
    r['sum_zero_density_total']=float(D0.sum())
    # windows around walls
    def win(c,Wn): 
        d=np.minimum((x-c)%N,(c-x)%N); return d<=Wn
    out={}
    for Wn in (8,16,24):
        wa=win(xa,Wn); wb=win(xb,Wn)
        out[Wn]=dict(zero_modes_A=float(D0[wa].sum()),zero_modes_B=float(D0[wb].sum()),
                     Q_A_zero_empty=float((asym-0.5*D0)[wa].sum()),Q_B_zero_empty=float((asym-0.5*D0)[wb].sum()),
                     asym_A=float(asym[wa].sum()),asym_B=float(asym[wb].sum()))
    r['windows']=out
    # density profile decay of zero modes: log-slope of D0 at far side of wall A (per site)
    prof=D0[xa:xa+20] if True else None
    # decay on the +m0 side (x<xa): sites xa-2.. xa-14
    L=D0[xa-14:xa-1][::-1]
    r['D0_profile_outside']=[float(v) for v in L[:12]]
    r['D0_decay_rate_per_site']=float(-np.polyfit(np.arange(2,10),np.log(L[2:10]),1)[0])
    r['expected_2m0_per_site(density,c=1 site/tick: 2 m0/c per cube/2?)']=float(2*m0)
    # check charge of zero-mode occupations: total charge for configs
    r['total_charge_all_zero_empty']=float(neg.sum()-8*N); r['total_charge_all_zero_filled']=float(neg.sum()+zero.sum()-8*N)
    json.dump(r,open(f'results_t3_{tag}.json','w'),indent=1)
    print(json.dumps(r,indent=1))
run(128,0.3,0,'sharp_m0.3'); run(128,0.15,0,'sharp_m0.15'); run(128,0.3,5,'smooth5_m0.3')
