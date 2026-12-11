# Test A: kinematics of two massless quanta on the walk's own dispersion
import numpy as np, json
np.set_printoptions(precision=6,suppress=True,linewidth=170)
def th(k):   # V* triplet-light band: cos 2 theta = prod cos k_a
    k=np.asarray(k,float); return 0.5*np.arccos(np.clip(np.prod(np.cos(k),axis=-1),-1,1))
def om(k):   # net walker: cos w = prod cos(k_a/2)  = 2 theta(k/2)
    return 2*th(np.asarray(k,float)/2)
dirs={'z':[0,0,1],'110':[1,1,0],'111':[1,1,1],'123':[1,2,3]}
res={}
# 1. concavity of theta over the zone: Hessian eigenvalues at random k, projected on the radial direction
rng=np.random.default_rng(1)
def hess(f,k,h=1e-4):
    H=np.zeros((3,3)); e=np.eye(3)
    for i in range(3):
        for j in range(3):
            H[i,j]=(f(k+h*e[i]+h*e[j])-f(k+h*e[i]-h*e[j])-f(k-h*e[i]+h*e[j])+f(k-h*e[i]-h*e[j]))/(4*h*h)
    return H
out={}
for name,f in (('theta',th),('omega_s',om)):
    cnt=0;tot=0;mx=-9;rad_pos=0
    for _ in range(4000):
        k=rng.uniform(-1.2,1.2,3)     # |k| up to ~2: well inside the zone region where theta is smooth
        if th(k)<1e-3 or np.prod(np.cos(k))>0.9999: continue
        H=hess(f,k); n=k/np.linalg.norm(k); r=n@H@n
        tot+=1; rad_pos+= r>1e-9; mx=max(mx,r)
    out[name]=dict(samples=tot,radial_second_derivative_positive=int(rad_pos),max_radial_2nd=float(mx))
res['concavity_radial']=out
# radial profile along each direction: theta(t n)/(t/2) vs t
prof={}
for nm,d in dirs.items():
    n=np.array(d,float);n/=np.linalg.norm(n)
    prof[nm]=[(t,float(th(t*n)/(t/2))) for t in (0.1,0.4,1.0,2.0)]
res['theta_over_linear']=prof
# 2. collinear energy profile at fixed K: E(z)=theta(zK n)+theta((1-z)K n); equal sharing minus end
col={}
for nm,d in dirs.items():
    n=np.array(d,float);n/=np.linalg.norm(n)
    row={}
    for K in (0.1,0.2,0.4,0.8):
        E_eq=2*th(K/2*n); E_end=th(K*n)
        zs=np.linspace(0,1,201); E=np.array([th(z*K*n)+th((1-z)*K*n) for z in zs])
        S=sum(n[a]**2*n[b]**2 for a in range(3) for b in range(a+1,3))
        row[K]=dict(E_eq=float(E_eq),E_end=float(E_end),diff=float(E_eq-E_end),argmax_z=float(zs[E.argmax()]),argmin_z=float(zs[E.argmin()]),S=float(S),diff_over_SK3=float((E_eq-E_end)/(S*K**3)) if S>0 else None)
    col[nm]=row
res['collinear_th']=col
col2={}
for nm,d in dirs.items():
    n=np.array(d,float);n/=np.linalg.norm(n)
    row={}
    for K in (0.1,0.2,0.4,0.8):
        E_eq=2*om(K/2*n); E_end=om(K*n)
        zs=np.linspace(0,1,201); E=np.array([om(z*K*n)+om((1-z)*K*n) for z in zs])
        row[K]=dict(diff=float(E_eq-E_end),argmax_z=float(zs[E.argmax()]),argmin_z=float(zs[E.argmin()]))
    col2[nm]=row
res['collinear_om']=col2
# 3. Hessian of E(q)=theta(K/2+q)+theta(K/2-q) at q=0 (relative momentum)
hs={}
for nm,d in dirs.items():
    n=np.array(d,float);n/=np.linalg.norm(n)
    K=0.4
    Ef=lambda q: th(K/2*n+q)+th(K/2*n-q)
    H=hess(Ef,np.zeros(3),h=1e-3)
    par=n@H@n
    # perpendicular block
    e1=np.cross(n,[0.3,0.5,0.7]);e1/=np.linalg.norm(e1);e2=np.cross(n,e1)
    Hp=np.array([[e1@H@e1,e1@H@e2],[e2@H@e1,e2@H@e2]])
    hs[nm]=dict(parallel=float(par),perp_eigs=np.linalg.eigvalsh(Hp).tolist(),perp_theory_2c_over_halfK=float(2*0.5/(K/2)) )
res['hessian_q0_K0.4']=hs
# 4. global extrema of E(q) over the zone, grid
def grid_extrema(f,K,n,L=96):
    g=(np.arange(L)+0.5)/L*2*np.pi-np.pi
    q=np.stack(np.meshgrid(g,g,g,indexing='ij'),-1)
    E=f(K/2*n+q)+f(K/2*n-q)
    i=np.unravel_index(E.argmin(),E.shape); j=np.unravel_index(E.argmax(),E.shape)
    return float(E.min()),q[i].tolist(),float(E.max()),q[j].tolist(),E
gl={}
for nm in ('z','111'):
    n=np.array(dirs[nm],float);n/=np.linalg.norm(n)
    K=0.4
    emin,qmin,emax,qmax,E=grid_extrema(th,K,n)
    gl[nm]=dict(Emin=emin,qmin=qmin,Emax=emax,qmax=qmax,theta_K=float(th(K*n)),two_theta_half=float(2*th(K/2*n)))
res['global_extrema_K0.4']=gl
json.dump(res,open('A1.json','w'),indent=1,default=float)
print(json.dumps(res,indent=1,default=float))
