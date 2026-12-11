import sys; sys.dont_write_bytecode = True
# Run 1889: the fall from rest of the walk (BOD-019 redone on the new footing). See lab_notes.md.
import sys,json,time
sys.dont_write_bytecode=True
sys.path.insert(0,'<local-path>')
import numpy as np
from fall1d import *
import ray3d as R3
from scipy.integrate import solve_ivp
from scipy.stats import qmc, norm
res={}
def pr(*a):
    print(*a,flush=True)
t00=time.time()

# ---------- 0. exact law vs Hamilton's equations of the point (1D), three fields ----------
pr("== 0. point particle: Hamilton's equations of N(y) w_e(q) against v^2 = 1 - sin^2 m / sin^2(m N0/N)")
res['point']=[]
for M,x0 in ((20.,500.),(200.,500.),(800.,500.)):
    F=Field(M)
    for m in (0.1,0.3,0.6,1.0):
        T=3000 if M<800 else 4000
        P=point(F,m,x0,T,dt=0.25,rec=10.0)
        r=P['N'][0]/P['N']; v=v_walk(P['t'],P['y'],P['N'],win=1)
        sel=(r>1.0005)&np.isfinite(v)&(r*m<3.0)
        dl=np.max(abs(v[sel]**2-v_lat2(m,r[sel]))) if sel.any() else np.nan
        de=np.max(abs(v[sel]**2-v_ein2(r[sel]))) if sel.any() else np.nan
        # relative difference lat vs Einstein at the largest r reached
        rmax=r[sel].max() if sel.any() else np.nan
        res['point'].append(dict(M=M,m=m,rmax=float(rmax),max_dev_from_lattice_law=float(dl),max_dev_from_Einstein=float(de),v2_walk_over_Einstein_at_rmax=float(v_lat2(m,rmax)/v_ein2(rmax))))
        pr(f"M={M:5.0f} m={m}: rmax={rmax:.3f}  max|v2_Hamilton - v2_lattice law|={dl:.2e} (finite-difference of record spacing)  max|v2_Hamilton - Einstein|={de:.2e}  v2_lat/v2_Ein at rmax={v_lat2(m,rmax)/v_ein2(rmax):.5f}")

# ---------- 1. the fall of a packet ----------
def analyse(F,m,x0,sig,T,tag,verbose=True,q0=0.0):
    t0=time.time()
    Rk=run_packet(F,m,x0,sig,T)
    En=run_ensemble(F,m,x0,sig,T)
    Pt=point(F,m,x0,T)
    dE=abs(Rk['E']-Rk['E'][0]).max(); dE2=abs(Rk['E2']-Rk['E2'][0]).max()
    # local speeds
    vP=v_walk(Rk['t'],Rk['y'],Rk['N']); vE=v_walk(En['t'],En['y'],En['N']); vPt=v_walk(Pt['t'],Pt['y'],Pt['N'])
    rP=Rk['N'][0]/Rk['N']; rE=En['N'][0]/En['N']
    xcen=F.x_of_y(Rk['y']); LN=Rk['N']/F.dNdy_x(xcen)
    ok=np.isfinite(vP)&(rP>1.002)&(sig/LN<0.15)
    d_lat=np.where(ok,abs(vP**2-v_lat2(m,rP)),np.nan); d_ein=np.where(ok,abs(vP**2-v_ein2(rP)),np.nan)
    d_ens=np.where(ok,abs(vP**2-vE**2),np.nan)
    # mass angle in local units: w_loc = E/Nbar, q_loc = <q>
    wl=Rk['E']/Rk['N']; meff=np.arccos(np.clip(np.cos(wl)/np.cos(Rk['q']),-1,1))
    wl_e=En['E']/En['N']; meff_e=np.arccos(np.clip(np.cos(wl_e)/np.cos(En['q']),-1,1))
    dy=Rk['y']-Rk['y'][0]; dyE=En['y']-En['y'][0]; dyP=Pt['y']-Pt['y'][0]
    out=dict(tag=tag,M=F.M,m=m,x0=x0,sig=sig,T=T,u0=float(F.u(x0)),N0=float(Rk['N'][0]),rfinal=float(rP[-1]),
        norm=Rk['norm'],E_drift=float(dE),E2_drift_rel=float(dE2/Rk['E2'][0]),
        max_dev_v2_from_lattice_law=float(np.nanmax(d_lat)),max_dev_v2_from_Einstein=float(np.nanmax(d_ein)),max_dev_v2_from_ensemble=float(np.nanmax(d_ens)),
        LN_min=float(LN.min()),sig_over_LN_max_used=float((sig/LN)[ok].max()),v2_walk_final=float(vP[ok][-1]),v2_lat_final=float(v_lat2(m,rP[ok][-1])),v2_ein_final=float(v_ein2(rP[ok][-1])),
        disp_walk=float(dy[-1]),disp_ens=float(dyE[-1]),disp_point=float(dyP[-1]),
        disp_walk_over_ens_minus1=float(dy[-1]/dyE[-1]-1),disp_ens_over_point_minus1=float(dyE[-1]/dyP[-1]-1),
        meff_mean=float(np.mean(meff[1:])),meff_max_dev=float(np.max(abs(meff[1:]-m))),meff_ens_max_dev=float(np.max(abs(meff_e[1:]-m))),
        q_final=float(Rk['q'][-1]))
    # single places: CDF of the packet vs ensemble at final time
    yfin=Rk['ylo']+np.arange(len(Rk['P'])); cdf=np.cumsum(Rk['P'])
    Xf=En['X']; Wf=En['W']; yE=F.y_of_x(Xf)
    cuts=np.array([-2.0,-1.0,0.0,1.0,2.0])*sig+En['y'][-1]
    cdfE=np.array([np.sum(Wf[yE<c]) for c in cuts]); cdfP=np.array([cdf[np.searchsorted(yfin,c)-1] for c in cuts])
    out['cdf_cuts_max_diff']=float(np.max(abs(cdfE-cdfP)))
    if verbose:
        pr(f"-- {tag}: M={F.M:g} x0={x0} u0={F.u(x0):.3f} N0={Rk['N'][0]:.4f} m={m} sigma={sig} T={T}  (r_final={rP[-1]:.3f}, {time.time()-t0:.0f}s)")
        pr(f"   |E(t)-E(0)|max={dE:.2e}  E2 rel drift={dE2/Rk['E2'][0]:.2e}  norm={Rk['norm']:.12f}")
        idx=[i for i in np.linspace(len(Rk['t'])//6,len(Rk['t'])-3,6).astype(int)]
        pr("   t      r=N0/N   v_walk   v_ens   v_lat   v_Ein  | v2walk-v2lat  v2walk-v2Ein | meff(walk) meff(ens)")
        for i in idx:
            pr(f"  {Rk['t'][i]:6.0f}  {rP[i]:.4f}  {np.sqrt(max(vP[i]**2,0)):.5f} {np.sqrt(max(vE[i]**2,0)):.5f} {np.sqrt(v_lat2(m,rP[i])):.5f} {np.sqrt(v_ein2(rP[i])):.5f} | {vP[i]**2-v_lat2(m,rP[i]):+.2e}  {vP[i]**2-v_ein2(rP[i]):+.2e} | {meff[i]:.5f} {meff_e[i]:.5f}")
        pr(f"   max over t: |v2-v2_lat|={out['max_dev_v2_from_lattice_law']:.2e} |v2-v2_Ein|={out['max_dev_v2_from_Einstein']:.2e} |v2_walk-v2_ens|={out['max_dev_v2_from_ensemble']:.2e}; displacement walk/ens-1={out['disp_walk_over_ens_minus1']:.2e}, ens/point-1={out['disp_ens_over_point_minus1']:.2e}; meff max dev walk={out['meff_max_dev']:.2e} ens={out['meff_ens_max_dev']:.2e}; CDF at -2..+2 sigma max diff={out['cdf_cuts_max_diff']:.2e}")
    return out

res['falls']=[]
pr("== 1. the fall of a packet from rest, 1D walk, three fields (weak u0=0.02, u0=0.2, strong u0=0.8)")
cases=[("weak",20.,500.,0.3,40,2000),("mid",200.,500.,0.3,40,1500)]
# strong: choose T where the point reaches r=3
Fs=Field(800.); Ps=point(Fs,0.3,500.,6000); rs=Ps['N'][0]/Ps['N']; Tstrong=float(Ps['t'][np.argmax(rs>3.0)]); pr("strong case: point reaches r=3 at t =",Tstrong)
cases.append(("strong",800.,500.,0.3,40,float(np.ceil(Tstrong/10)*10)))
for tag,M,x0,m,sig,T in cases:
    res['falls'].append(analyse(Field(M),m,x0,sig,T,tag))

# ---------- 2. sweeps ----------
pr("== 2. sweeps on the mid field (u0 = 0.2): packet width sigma and mass angle m")
res['sweep_sigma']=[]; res['sweep_m']=[]
F=Field(200.)
for sig in (20,40,80,160):
    res['sweep_sigma'].append(analyse(F,0.3,500.,sig,1500,f"sigma{sig}",verbose=False))
for m in (0.1,0.3,0.6,1.0):
    res['sweep_m'].append(analyse(F,m,500.,40,1500,f"m{m}",verbose=False))
pr(" sigma | max|v2-v2lat| | max|v2-v2Ein| | max|v2w-v2ens| | disp w/ens-1 | ens/point-1 | meff max dev | CDF diff")
for o in res['sweep_sigma']:
    pr(f" {o['sig']:5d} | {o['max_dev_v2_from_lattice_law']:.2e} | {o['max_dev_v2_from_Einstein']:.2e} | {o['max_dev_v2_from_ensemble']:.2e} | {o['disp_walk_over_ens_minus1']:+.1e} | {o['disp_ens_over_point_minus1']:+.1e} | {o['meff_max_dev']:.2e} | {o['cdf_cuts_max_diff']:.1e}")
pr("   m  | max|v2-v2lat| | max|v2-v2Ein| | max|v2w-v2ens| | disp w/ens-1 | rfinal | v2lat/v2Ein-1 at end")
for o in res['sweep_m']:
    pr(f" {o['m']:4.1f} | {o['max_dev_v2_from_lattice_law']:.2e} | {o['max_dev_v2_from_Einstein']:.2e} | {o['max_dev_v2_from_ensemble']:.2e} | {o['disp_walk_over_ens_minus1']:+.1e} | {o['rfinal']:.3f} | {o['v2_lat_final']/o['v2_ein_final']-1:+.3e}")

# ---------- 3. conservation: control with a clock that changes in time ----------
pr("== 3. the far frequency: steady rule (E conserved) against a rule that changes in time (control)")
F=Field(200.); m=0.3; x0=500.; sig=40
y0=F.y_of_x(x0); ch=build_chain(F,m,y0); psi=ch.packet(700,sig)
E0=ch.stats(psi)[2]; Eh=[]; Ec=[]
psi_c=psi.copy()
for i in range(300):
    psi=cheb_step(ch,psi,5.0); 
    Eh.append(ch.stats(psi)[2])
    tcur=i*5.0
    Nv=ch.Narr*(1+0.2*np.sin(2*np.pi*tcur/1500.)*np.tanh((np.arange(ch.n)-700.)/150.))      # a clock that is not steady and not uniform
    psi_c=cheb_step(ch,psi_c,5.0,Nv=Nv); Ec.append(ch.stats(psi_c,Nv=ch.Narr)[2])   # energy of the steady rule's H
res['conservation']=dict(E0=float(E0),steady_max_drift=float(max(abs(np.array(Eh)-E0))),time_dependent_max_drift=float(max(abs(np.array(Ec)-E0))))
pr(f" steady: max|<H>(t)-<H>(0)| over 1500 ticks = {res['conservation']['steady_max_drift']:.2e}; clock varying in time by 20%: {res['conservation']['time_dependent_max_drift']:.2e}  (<H> = {E0:.6f})")

# ---------- 4. light in the walk: m = 0 ----------
pr("== 4a. light in the 1D walk (m=0): coordinate speed")
F=Field(200.); 
Rl=run_packet(F,0.0,500.,40,600,q0=0.4)
vl=v_walk(Rl['t'],Rl['y'],Rl['N'],win=2); okl=np.isfinite(vl)
# the packet starts moving right; N changes slowly; compare dy/dt to N (places per tick)
xc=F.x_of_y(Rl['y']); 
res['light1d']=dict(max_dev_speed_over_N_minus1=float(np.nanmax(abs(vl[okl]-1))),n_records=int(okl.sum()),E_drift=float(abs(Rl['E']-Rl['E'][0]).max()),
    max_dev_xspeed_over_NoverPsi2=float(np.nanmax(abs((np.gradient(xc,Rl['t'])/ (Rl['N']/F.psi2(xc)))[2:-2]-1))))
pr(f" max |(dy/dt)/N - 1| = {res['light1d']['max_dev_speed_over_N_minus1']:.2e}; max |(dx/dt)/(N/psi^2) - 1| = {res['light1d']['max_dev_xspeed_over_NoverPsi2']:.2e}  (the packet's spread makes the packet-average N differ from N at the centre)")
pr("== 4b. light bending (3D rays on the lattice shell, m=0), impact b along y, ray along x")
def deflection(k0,M,b,X=2.0e4,m=0.0):
    def f(t,s):
        Xv=s[:3][None]; Pv=s[3:][None]; a,bb=R3.rhs(Xv,Pv,m,M); return np.r_[a[0],bb[0]]
    s0=np.r_[-X,b,0,k0*(1+M/(2*np.hypot(X,b)))**2,0,0]   # flat-space momentum per place k0 far away; p = k psi^2
    s0[3]=k0*(1+M/(2*np.hypot(X,b)))**2
    ev=lambda t,s: s[0]-X; ev.terminal=True
    sol=solve_ivp(f,[0,5*X/0.5],s0,method='DOP853',rtol=1e-12,atol=1e-13,events=ev)
    s=sol.y[:,-1]; v=f(0,s)[:3]
    return np.arctan2(v[1],v[0])
res['bending']=[]
M=0.02; b=100.
for k0 in (0.02,0.5,1.0,1.5,2.0):
    ang=deflection(k0,M,b); x=k0/2
    res['bending'].append(dict(k0=k0,angle=float(ang),over_4M_over_b=float(-ang/(4*M/b)),over_Newton_2M_over_b=float(-ang/(2*M/b)),xcotx=float(x/np.tan(x))))
    pr(f" k0={k0:4.2f}: deflection = {-ang:.6e} rad;  /(4M/b) = {-ang/(4*M/b):.5f} (Einstein 1; Newton 0.5);  (k/2)cot(k/2) = {x/np.tan(x):.5f}")
pr(f" ratio of the angle to the small-k angle: "+", ".join(f"{b_['angle']/res['bending'][0]['angle']:.5f}" for b_ in res['bending']))

# ---------- 5. 3D: radial fall along a cube axis and along a body diagonal ----------
pr("== 5. 3D BCC combined step: radial fall from rest, point and Wigner ensemble (6D Sobol, 2^14 rays), m=0.3")
res['fall3d']=[]
def v3(M,m,n,r0,T,dt=0.5,ens=False,sig=25.0):
    N0=R3.Nr(M,r0)
    if not ens:
        X=(r0*n)[None,:]; P=np.zeros((1,3)); w=np.ones(1)
    else:
        z=norm.ppf(qmc.Sobol(6,scramble=True,seed=11).random_base2(14)); 
        z=np.concatenate([z,-z]); X=r0*n[None,:]+sig*z[:,:3]; 
        # rays at rest on average: p = psi^2 k, k ~ Normal(0, 1/(2 sigma)); flat-space k = p/psi^2 -> use local psi at release
        psi0=(1+M/(2*r0))**2; P=psi0*z[:,3:]/(2*sig)
    out=R3.rk4(X,P,m,M,dt,int(T/dt),20)
    ts=np.array([o[0] for o in out]); rb=np.array([np.mean(np.linalg.norm(o[1],axis=-1)) for o in out])
    Nb=np.array([np.mean(R3.Nr(M,np.linalg.norm(o[1],axis=-1))) for o in out])
    psb=np.array([np.mean((1+M/(2*np.linalg.norm(o[1],axis=-1)))**2) for o in out])
    v=np.full(len(ts),np.nan)
    for i in range(1,len(ts)-1): v[i]=-2*(rb[i+1]-rb[i-1])/(ts[i+1]-ts[i-1])*psb[i]/Nb[i]
    return ts,rb,Nb,v
def diag_law(m,r):
    C=np.cos(m*r)/np.cos(m); th=np.arccos(C**(1/3)); return (np.sqrt(3)*np.cos(m)*np.cos(th)**2*np.sin(th)/np.sin(m*r))**2
for M,r0,Tmax in ((40.,100.,1100.),(160.,100.,2500.)):
    for name,n in (("axis",np.array([1.,0,0])),("diag",np.ones(3)/np.sqrt(3))):
        m=0.3
        ts,rb,Nb,v=v3(M,m,n,r0,Tmax)
        rr=Nb[0]/Nb; ok=np.isfinite(v)&(rr>1.002)&(rr<3.0)
        law=v_lat2(m,rr) if name=="axis" else diag_law(m,rr)
        d_law=np.max(abs(v[ok]**2-law[ok])); d_ein=np.max(abs(v[ok]**2-v_ein2(rr[ok]))); rmx=rr[ok].max()
        ts2,rb2,Nb2,v2_=v3(M,m,n,r0,Tmax,ens=True)
        rr2=Nb2[0]/Nb2; ok2=np.isfinite(v2_)&(rr2>1.002)&(rr2<1.5)
        d_ens=np.max(abs(v2_[ok2]**2-law_ens)) if False else np.nan
        # ensemble vs point at the same record
        j=np.where(ok2)[0]; 
        ratio=(rb2[j[-1]]-rb2[0])/(rb[j[-1]]-rb[0])-1 if j.size else np.nan
        d_e_law=np.max(abs(v2_[ok2]**2-(v_lat2(m,rr2[ok2]) if name=="axis" else diag_law(m,rr2[ok2])))) if ok2.any() else np.nan
        rec=dict(M=M,u0=M/(2*r0),dir=name,m=m,rmax_point=float(rmx),point_max_dev_from_law=float(d_law),point_max_dev_from_Einstein=float(d_ein),
                 ens_max_dev_from_law=float(d_e_law),ens_over_point_displacement_minus1=float(ratio),
                 v2_law_over_Einstein_at_rmax=float((v_lat2(m,rmx) if name=="axis" else diag_law(m,rmx))/v_ein2(rmx)))
        res['fall3d'].append(rec)
        pr(f" M={M:g} (u0={M/(2*r0):.2f}) {name}: point rmax={rmx:.2f}: max|v2-law|={d_law:.1e}, max|v2-Ein|={d_ein:.1e}, law/Ein at rmax={rec['v2_law_over_Einstein_at_rmax']:.4f}; ensemble (sigma=25 cube sides, r<1.5): max|v2-law|={d_e_law:.1e}, displacement ens/point-1={ratio:+.1e}")
json.dump(res,open('<local-path>','w'),indent=1,default=float)
pr("total time",time.time()-t00)
