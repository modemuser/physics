import sys,json,numpy as np
sys.path.insert(0,'<local-path>')
from lib import *
A=json.load(open('<local-path>'))
def load(d,mode,T): return json.load(open('<local-path>'%(d,mode,T)))
def coh(d,T):
    r=load(d,'coh',T); rc=np.array(r['rc']); F=np.array(r['F']); snap=np.array(r['snap']); cnt=np.array(r['cnt'])
    a=np.sqrt(d/(d+1.0)); c0=1/np.sqrt(d+1.0); Ap=A[str(d)]
    K=Ap['pred_r^(d-1)F_coh']
    out=dict(d=d,T=T,c0=c0,K_pred=K)
    Ff=F[-1]
    # profile r^(d-1) F at several r
    rs=[1.5,2,3,4,6,8,10,15,20,30,50,100,150]
    prof=[]
    for rr in rs:
        i=np.argmin(abs(rc-rr)); 
        if rc[i]<0.5*c0*T and cnt[i]>0: prof.append((float(rc[i]),float(rc[i]**(d-1)*Ff[i]),float(rc[i]**(d-1)*Ff[i]/K)))
    out['r^(d-1)F_and_over_pred']=prof
    # convergence: F(T)/F(0.75T) at each r; only r where this ratio < 1.03 (front long passed) and r>lo
    j=np.argmin(abs(snap-0.75*snap[-1])); ratio=Ff/np.maximum(F[j],1e-300)
    conv=(ratio<1.03)&(cnt>0)&(Ff>0)
    out['converged_rmax']=float(rc[conv&(rc>3)].max()) if (conv&(rc>3)).any() else None
    sl=[]
    for lo in (3.0,4.0,5.0):
        rmax=out['converged_rmax']
        if rmax is None: break
        for hi in (0.5,0.75,1.0):
            sel=conv&(rc>lo)&(rc<=hi*rmax)
            if sel.sum()<4: continue
            sl.append(float(np.polyfit(np.log(rc[sel]),np.log(Ff[sel]),1)[0]))
    out['slopes_windows']=sl; out['slope_mean']=float(np.mean(sl)) if sl else None; out['slope_std']=float(np.std(sl)) if sl else None
    sel=conv&(rc>3); out['conv_ratio_to_pred_median_and_range']=[float(np.median((rc**(d-1)*Ff/K)[sel])),float((rc**(d-1)*Ff/K)[sel].min()),float((rc**(d-1)*Ff/K)[sel].max())] if sel.any() else None
    out['slope_pred']=-(d-1)
    # front: t at which F(r,t) reaches 50 percent and 10 percent of its final value (final taken at snap[-1], valid where front passed)
    fr=[]
    for rr in [3,5,8,12,20,30,45,70,100,150,250,400,600,1000]:
        i=np.argmin(abs(rc-rr))
        if rc[i]>0.55*c0*T or cnt[i]==0: continue
        f=F[:,i]; fin=f[-1]
        if fin<=0: continue
        t50=np.interp(0.5*fin,f,snap); t10=np.interp(0.1*fin,f,snap)
        fr.append((float(rc[i]),float(t10),float(t50)))
    out['front_r_t10_t50']=fr
    if len(fr)>=3:
        r_=np.array([x[0] for x in fr]); t_=np.array([x[2] for x in fr])
        p=np.polyfit(t_[-6:],r_[-6:],1); out['c_eff_front_from_t50_slope']=float(p[0]); out['t50_over_r_last']=float(t_[-1]/r_[-1])
    # localised part: weight sitting within r<2 : cumulative weight / t
    return out
def cls(d,T):
    r=load(d,'cls',T); rc=np.array(r['rc']); F=np.array(r['F']); snap=np.array(r['snap']); cnt=np.array(r['cnt']); w=r['wbin']
    D=Dcoef(d); rs_=rho_s(d); Om=Omega[d]
    out=dict(d=d,T=T,D=D)
    # gradient from bin differences: -dF/dr at midpoints; steady value 1/(D rho_s Omega r^(d-1))
    res=[]
    for rr in ([2,3,4,6,8,12,16,24,32,48] if d>1 else [2,3,5,8,12,20,30,50,80,120,200]):
        i=np.argmin(abs(rc-rr)); 
        if i<1 or i+1>=len(rc) or cnt[i+1]==0: continue
        # use central difference of F across bins i-1,i+1 (distance 2 bins)
        g=-(F[:,i+1]-F[:,i-1])/(rc[i+1]-rc[i-1])
        steady=1/(D*rs_*Om*rc[i]**(d-1))
        frac=g/steady
        if frac[-1]<0.6: res.append((float(rc[i]),float(frac[-1]),None,None)); continue
        t50=float(np.interp(0.5,frac,snap)) if frac.max()>0.5 else None
        res.append((float(rc[i]),float(frac[-1]),t50, (t50*D/rc[i]**2 if t50 else None)))
    out['grad_fraction_final_t50_t50D_over_r2']=res
    # F at origin growth, d=1,2
    F0=F[:,0]; out['F0']=[(int(s),float(f)) for s,f in zip(snap[::max(1,len(snap)//8)],F0[::max(1,len(snap)//8)])]
    return out
if __name__=='__main__':
    R={}
    for spec in sys.argv[1:]:
        kind,d,T=spec.split(':'); d=int(d);T=int(T)
        R[spec]=(coh if kind=='coh' else cls)(d,T)
        print(json.dumps(R[spec],indent=None,default=float)); print()
    json.dump(R,open('<local-path>'%('_'.join(a.replace(':','') for a in sys.argv[1:])),'w'),default=float)
