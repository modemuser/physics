import numpy as np, json, sys, time
rng=np.random.default_rng(1632)
OUT='<local-path>'
R={}
s=0.5*np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)  # s_i
def pof(k,nu): return s@k-nu
def cosw(k,nu): return np.cos(pof(k,nu)).mean()
def omega(k,nu): return np.arccos(np.clip(cosw(k,nu),-1,1))
# ---------- 1 kinematics
def uv(k,nu):
    p=pof(k,nu); a=np.sin(p); sw=np.sin(omega(k,nu))
    return -a.sum()/(4*sw), (a[:,None]*s).sum(0)/(4*sw)
def I_exact(k,nu):
    p=pof(k,nu); c=np.cos(p); return (1-(c**2).mean())/(1-c.mean()**2)
mx=0; mI=0; Imax=0; vmax=0; viol=0
for _ in range(2000):
    k=rng.uniform(-3,3,3); nu=rng.uniform(0.05,3.0)
    w=omega(k,nu)
    if np.sin(w)<1e-6: continue
    h=1e-6
    u_fd=(omega(k,nu+h)-omega(k,nu-h))/(2*h)
    v_fd=np.array([(omega(k+h*e,nu)-omega(k-h*e,nu))/(2*h) for e in np.eye(3)])
    u,v=uv(k,nu)
    mx=max(mx,abs(u-u_fd),np.abs(v-v_fd).max())
    I=u*u+4*v@v
    mI=max(mI,abs(I-I_exact(k,nu)))
    Imax=max(Imax,I); vmax=max(vmax,np.sqrt(v@v))
R['1_formula_vs_finite_difference_maxerr']=mx
R['1_I_vs_closed_form_maxerr']=mI
R['1_I_max_over_2000_random']=Imax; R['1_|v|_max_over_random']=vmax
# expansion: I = 1 - Var(p_i^2)/(4 <p^2>) + O(p^4)
rows=[]
for eps in [0.4,0.2,0.1,0.05]:
    errs=[]
    for _ in range(50):
        k=eps*rng.normal(size=3); nu=eps*rng.uniform(0.2,1)
        p=pof(k,nu); lead=1-np.var(p**2)/(4*np.mean(p**2))
        errs.append(((1-I_exact(k,nu))/(1-lead) if abs(1-lead)>1e-12 else np.nan))
    rows.append((eps,float(np.nanmedian(errs))))
R['1_ratio_(1-I)/(leading 1-I) median by eps']=rows
# I = 1 families
def Iat(k,nu): return I_exact(np.array(k,float),nu)
R['1_I_at_rest']=Iat([0,0,0],0.7)
nu0=0.4
R['1_I_on_k=2nu(1,1,1)']=Iat([2*nu0]*3,nu0)
R['1_v_on_that_family']=[float(x) for x in uv(np.array([2*nu0]*3),nu0)[1]]
R['1_u_on_that_family']=float(uv(np.array([2*nu0]*3),nu0)[0])
R['1_I_light_nu0_k=(.5,0,0)']=Iat([.5,0,0],0.0)
R['1_I_small_k_nu=.3_k=(.2,.1,0)']=Iat([.2,.1,0],0.3)
R['1_u_light_nu0_k=(.3,.3,.3)']=float(uv(np.array([.3,.3,.3]),0.0)[0])
# ---------- 2 boost
c=0.5
def boost(w,k,beta,n):
    g=1/np.sqrt(1-beta**2/c**2); kp=k@n
    wp=g*(w-beta*kp); kpp=g*(kp-beta*w/c**2)
    return wp, k+(kpp-kp)*n
rows=[]
for eps in [0.2,0.1,0.05,0.025]:
    ms=[];hs=[]
    for _ in range(200):
        k=eps*rng.normal(size=3); nu=eps*rng.uniform(0.3,1.0)
        n=rng.normal(size=3); n/=np.linalg.norm(n)
        beta=c*rng.uniform(0.1,0.6)
        w=omega(k,nu); wp,kp=boost(w,k,beta,n)
        d=wp-omega(kp,nu); ms.append(abs(d)/w)
        # predicted from Q4: dw ~ [Q4(k)-Q4(k')]/(2w)
        def Q4(k,nu):
            kx,ky,kz=k; return -(kx*kx*ky*ky+kx*kx*kz*kz+ky*ky*kz*kz)/48-nu*nu*(k@k)/12+kx*ky*kz*nu/4
        dp=(Q4(k,nu)-Q4(kp,nu))/(wp+omega(kp,nu))
        hs.append(abs(d-dp)/max(abs(d),1e-30))
    rows.append((eps,float(np.median(ms)),float(np.median(hs))))
R['2_boost_mismatch_rel_median_and_Q4_prediction_relerr']=rows
sl=np.polyfit(np.log([r[0] for r in rows]),np.log([r[1] for r in rows]),1)[0]
R['2_boost_mismatch_scaling_exponent_rel']=float(sl)
# which part of Q4 dominates: switch off pieces
def part(eps,which):
    out=[]
    for _ in range(300):
        k=eps*rng.normal(size=3); nu=eps*rng.uniform(0.3,1.0)
        n=rng.normal(size=3); n/=np.linalg.norm(n); beta=c*rng.uniform(0.1,0.6)
        w=np.sqrt(nu**2+k@k/4); wp,kp=boost(w,k,beta,n)
        kx,ky,kz=k; kpx,kpy,kpz=kp
        f={'mass_dependent_c(-nu^2k^2/12)':lambda k,nu:-nu*nu*(k@k)/12,
           'k4_anisotropy':lambda k,nu:-(k[0]**2*k[1]**2+k[0]**2*k[2]**2+k[1]**2*k[2]**2)/48,
           'handed(nu kxkykz/4)':lambda k,nu:k[0]*k[1]*k[2]*nu/4}[which]
        out.append(abs(f(k,nu)-f(kp,nu))/(2*w)/w)
    return float(np.median(out))
R['2_parts_relative_size_at_eps=.1']={q:part(0.1,q) for q in ['mass_dependent_c(-nu^2k^2/12)','k4_anisotropy','handed(nu kxkykz/4)']}
# boost with a mass-dependent c: c(nu)^2 = nu cot(nu)/4 : exact-in-k leading check
def omega_c(k,nu): return np.sqrt(nu**2+nu/np.tan(nu)*(k@k)/4)
mm=[]
for _ in range(200):
    eps=0.1; k=eps*rng.normal(size=3); nu=0.3
    cn=np.sqrt(nu/np.tan(nu))/2; n=rng.normal(size=3); n/=np.linalg.norm(n); beta=cn*0.4
    w=omega_c(k,nu); g=1/np.sqrt(1-beta**2/cn**2); kp=k@n
    wp=g*(w-beta*kp); kq=g*(kp-beta*w/cn**2); k2=k+(kq-kp)*n
    mm.append(abs(wp-omega_c(k2,nu)))
R['2_with_c(nu)^2=nu cot nu/4_boost_mismatch_of_k^2_law']=float(np.max(mm))
# ---------- 3 BZ
def omega_signed_cos(k,nu): return cosw(k,nu)
ok=[];
for _ in range(500):
    k=rng.uniform(-3,3,3); nu=rng.uniform(-3,3); j=rng.integers(4)
    ok.append(abs(cosw(k+2*np.pi*s[j],nu-np.pi/2)-cosw(k,nu)))
R['3_(k+2pi s_j, nu-pi/2) same cos w, max diff']=float(max(ok))
R['3_(-k,-nu) same, max diff']=float(max(abs(cosw(-k,-nu)-cosw(k,nu)) for k in rng.uniform(-3,3,(200,3)) for nu in [rng.uniform(-3,3)]))
R['3_(k,nu+pi) gives -cos w, max |sum|']=float(max(abs(cosw(k,nu+np.pi)+cosw(k,nu)) for k in rng.uniform(-3,3,(200,3)) for nu in [rng.uniform(-3,3)]))
R['3_(-k,pi-nu) gives -cos w, max |sum|']=float(max(abs(cosw(-k,np.pi-nu)+cosw(k,nu)) for k in rng.uniform(-3,3,(200,3)) for nu in [rng.uniform(-3,3)]))
k=np.array([.4,.5,.6]);nu=.7
R['3_handed: w(k,nu)-w(-k,nu) for k=(.4,.5,.6),nu=.7']=float(omega(k,nu)-omega(-k,nu))
R['3_kx->kx+2pi : cos w -> -cos w (sum)']=float(cosw(k+np.array([2*np.pi,0,0]),nu)+cosw(k,nu))
R['3_kx->kx+4pi: same (diff)']=float(cosw(k+np.array([4*np.pi,0,0]),nu)-cosw(k,nu))
# c(nu)^2 at small k
R['3_c(nu)^2 = nu cot(nu)/4 at nu=0.3,pi/4,pi/2,2']=[0.3/np.tan(0.3)/4,np.pi/4/np.tan(np.pi/4)/4,np.pi/2/np.tan(np.pi/2)/4,2/np.tan(2)/4]
# check exact small-k law: w^2 vs nu^2+nu cot nu k^2/4
kk=1e-2*np.array([1.,2,-1]);nu=0.9
R['3_exact w^2 minus (nu^2+nu cot nu k^2/4) at k~0.024 (should be O(k^3 .. k^4))']=float(omega(kk,nu)**2-(nu**2+nu/np.tan(nu)*(kk@kk)/4))
json.dump(R,open(OUT,'w'),indent=1,default=float)
for k_,v_ in R.items(): print(k_,v_)
