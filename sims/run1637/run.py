import numpy as np, itertools, json, sympy as sp, random
from fractions import Fraction as Fr
OUT={}
# ---- E8 roots (Euclid coords, roots norm 2)
R=[]
for i in range(8):
    for j in range(i+1,8):
        for a in (1,-1):
            for b in (1,-1):
                v=[0]*8; v[i]=a; v[j]=b; R.append(tuple(Fr(x) for x in v))
for s in itertools.product((1,-1),repeat=8):
    if s.count(-1)%2==0: R.append(tuple(Fr(x,2) for x in s))
assert len(R)==240
E=np.array([[float(x) for x in r] for r in R])
G=E@E.T
# ---- Part 1: Bloch operator check
rng=np.random.default_rng(1)
steps=[]  # (j, e index, sign)
for j in range(4):
    for a in range(240): steps.append((j,a,1))
for j in range(4):
    for a in range(240): steps.append((j,a,-1))
q=len(steps)
idx={s:i for i,s in enumerate(steps)}
# reverse of +(n_j+e) is -(n_j+e) = (j, a, -1)
rev=np.zeros(q,int)
for (j,a,sg),i in idx.items(): rev[i]=idx[(j,a,-sg)]
def U(p,xi):
    ph=np.array([sg*(p[j]+E[a]@xi) for (j,a,sg) in steps])
    S=2.0/q*np.ones((q,q))-np.eye(q)
    M=np.diag(np.exp(1j*ph))@S
    Um=np.zeros((q,q),complex); Um[rev,:]=M   # arrival on reverse link
    return Um,ph
def Theta(xi): return np.mean(np.cos(E@xi))
chk=[]
for t in range(3):
    p=rng.normal(size=4)*0.7; xi=rng.normal(size=8)*0.4
    Um,ph=U(p,xi)
    ev=np.linalg.eigvals(Um)
    flat=np.sum(np.abs(np.abs(ev-1)<1e-8)|(np.abs(ev+1)<1e-8))
    nf=ev[(np.abs(ev-1)>1e-6)&(np.abs(ev+1)>1e-6)]
    cw=np.mean(np.cos(ph)); cw2=Theta(xi)*np.mean(np.cos(p))
    chk.append(dict(unitary_err=float(np.abs(Um.conj().T@Um-np.eye(q)).max()),n_flat=int(flat),n_nonflat=len(nf),
        cos_nonflat=[float(np.cos(np.angle(x))) for x in nf],cos_mean_steps=float(cw),cos_product_form=float(cw2)))
OUT['bloch']=chk
# ---- Part 1b: Theta series, exact moments via Fractions
def pw(x,k): return sum(sum(a*b for a,b in zip(x,r))**k for r in R)
_rg=random.Random(5)
pts=[tuple(Fr(_rg.randint(-3,3)) for _ in range(8)) for s in range(60)]
pts=[x for x in pts if any(x)]
mom={}
for k in (2,4,6,8):
    x=pts[0]; n2=sum(a*a for a in x)
    mom[k]=[pw(x,k)/n2**(k//2) for x in pts[:6]]
OUT['moments']={k:[str(v) for v in vs] for k,vs in mom.items()}
# fit Lambda = sum_e (x.e)^8 - 30|x|^8 in D8 invariants: p2^4,p2^2 p4,p4^2,p2 p6,p8,prod
def basis(x):
    p=lambda k: sum(a**k for a in x)
    pr=1
    for a in x: pr*=a
    return [p(2)**4,p(2)**2*p(4),p(4)**2,p(2)*p(6),p(8),pr]
rows=[];rhs=[]
for x in pts[:20]:
    n2=sum(a*a for a in x)
    rows.append(basis(x)); rhs.append(pw(x,8)-30*n2**4)
Mx=sp.Matrix([[sp.Rational(v.numerator,v.denominator) for v in r] for r in rows])
bx=sp.Matrix([sp.Rational(v.numerator,v.denominator) for v in rhs])
sol=(Mx.T*Mx).LUsolve(Mx.T*bx)
res=(Mx*sol-bx).norm()
OUT['Lambda_fit']=dict(coeffs=[str(s) for s in sol],names=['p2^4','p2^2 p4','p4^2','p2 p6','p8','x1..x8'],residual=str(res))
# check on the other 20 points
ok=True
for x in pts[20:40]:
    n2=sum(a*a for a in x)
    pred=sum(sol[i]*sp.Rational(v.numerator,v.denominator) for i,v in enumerate(basis(x)))
    if pred!=sp.Rational((pw(x,8)-30*n2**4).numerator,(pw(x,8)-30*n2**4).denominator): ok=False
OUT['Lambda_fit_holdout_exact']=ok
# values of Lambda on special points
def Lam(x): return pw(x,8)-30*sum(a*a for a in x)**4
sp_pts={'e1':(1,0,0,0,0,0,0,0),'root(1,1,0..)':(1,1,0,0,0,0,0,0),'(1/2)^8':tuple(Fr(1,2) for _ in range(8)),'(1,1,1,1,0,0,0,0)':(1,1,1,1,0,0,0,0),'(2,0..)':(2,0,0,0,0,0,0,0)}
OUT['Lambda_values']={k:str(Lam(tuple(Fr(a) for a in v))/sum(Fr(a)**2 for a in v)**4) for k,v in sp_pts.items()}
# Taylor check numeric
for xi in [rng.normal(size=8)*0.3]:
    n2=xi@xi
    # Lambda numeric
    L8=np.sum((E@xi)**8)-30*n2**4
    ser=1-n2/8+n2**2/160-n2**3/5760+n2**4/322560+L8/(240*40320*8*0+9676800*1.0)*0  # placeholder
    ser=1-n2/8+n2**2/160-n2**3/5760+(30*n2**4+L8)/(240*40320)
    OUT['series_check']=dict(Theta=float(Theta(xi)),series8=float(ser),err=float(Theta(xi)-ser),order=float(n2**5))
# ---- Part 1c: Weyl invariance, Coxeter element
def refl(v,r): return v-(v@r)*r   # r.r=2 -> v - (v.r) r
Bo=[np.array([.5,-.5,-.5,-.5,-.5,-.5,-.5,.5])]+[np.array(v,float) for v in ([1,1,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0],[0,-1,1,0,0,0,0,0],[0,0,-1,1,0,0,0,0],[0,0,0,-1,1,0,0,0],[0,0,0,0,-1,1,0,0],[0,0,0,0,0,-1,1,0])]
Bo=np.array(Bo)
assert np.allclose(Bo@Bo.T,Bo@Bo.T) and set(np.round(np.diag(Bo@Bo.T)))=={2.0}
def cox(v):
    for r in Bo: v=refl(v,r)
    return v
xi=rng.normal(size=8)
OUT['weyl']=dict(theta_xi=float(Theta(xi)),theta_cox=float(Theta(cox(xi))),theta_refl=float(Theta(refl(xi,E[5]))),
  Lam_xi=float(np.sum((E@xi)**8)),Lam_cox=float(np.sum((E@cox(xi))**8)))
Cm=np.eye(8)
for r in Bo:
    Rm=np.array([refl(e,r) for e in np.eye(8)]).T; Cm=Rm@Cm
ev=np.linalg.eigvals(Cm); ang=np.sort(np.round(np.angle(ev)/(2*np.pi)*30).astype(int))
OUT['coxeter_exponents(angles*30/2pi)']=[int(a) for a in ang]
# ---- Part 1d: min, zeros of Theta
from scipy.optimize import minimize
best=(2,None)
for t in range(400):
    x0=rng.normal(size=8)*rng.uniform(0.5,4)
    r=minimize(Theta,x0,method='BFGS')
    if r.fun<best[0]: best=(r.fun,r.x)
OUT['min_Theta']=float(best[0]); xm=best[1]
# classify the minimum: norm and value on roots
OUT['min_xi_norm2']=float(xm@xm); 
OUT['min_e_dot_xi_over_pi_hist']=sorted(set(np.round((E@xm)/np.pi,3)))
# smallest |xi| with Theta=0
from scipy.optimize import minimize as mn
bz=(1e9,None)
for t in range(300):
    x0=rng.normal(size=8)*rng.uniform(0.5,3)
    r=mn(lambda x:x@x,x0,constraints=[{'type':'eq','fun':Theta}],method='SLSQP',options=dict(maxiter=300,ftol=1e-14))
    if abs(Theta(r.x))<1e-9 and r.x@r.x<bz[0]: bz=(r.x@r.x,r.x)
OUT['min_norm2_zero_of_Theta']=float(bz[0])
# radial first zero along directions
def firstzero(d):
    d=d/np.sqrt(d@d); f=lambda s:Theta(s*d); s=0.0
    for s in np.linspace(0,12,12001):
        if f(s)<=0:
            from scipy.optimize import brentq
            return float(brentq(f,s-0.001,s))
    return None
dirs={'root':E[0],'norm4 (1,1,1,1,0..)':np.array([1,1,1,1,0,0,0,0.]),'(1,0,..)':np.eye(8)[0],'spinor-root':E[-1],'(1,1,1,1,1,1,1,1)':np.ones(8)}
OUT['radial_first_zero']={k:firstzero(v) for k,v in dirs.items()}
# fraction of torus with Theta<0 (Monte Carlo over fundamental cell of 2pi Q)
Bmat=Bo # rows = simple roots; xi = 2 pi * c . (dual basis = Bo^{-T}) ; fundamental cell of 2pi Q^* = 2pi Q
smp=rng.random((200000,8))@Bo*2*np.pi
th=np.mean(np.cos(smp@E.T),axis=1)
OUT['MC_frac_Theta_neg']=float(np.mean(th<0)); OUT['MC_mean']=float(th.mean()); OUT['MC_var_times240']=float(th.var()*240)
# ---- Part 2: quartic via sympy
k1,k2,k3,nu,r_,eps=sp.symbols('k1 k2 k3 nu r eps')
ss=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
pp=[sp.Rational(1,2)*(a*k1+b*k2+c*k3)-nu for a,b,c in ss]
C=sum(sp.cos(p) for p in pp)/4
Th=sp.cos(sp.sqrt(r_*8)/ (2*sp.sqrt(2))) if False else 1-r_/8+r_**2/160-r_**3/5760
expr=lambda: None
w2=sp.symbols('w2')
sub={k1:eps*k1,k2:eps*k2,k3:eps*k3,nu:eps*nu,r_:eps**2*r_}
Cs=sp.series(C.subs(sub),eps,0,5).removeO()
Ths=sp.series(Th.subs(sub),eps,0,5).removeO()
prod=sp.expand(sp.series(Cs*Ths,eps,0,5).removeO())
x2,x4=sp.symbols('x2 x4')
lhs=1-(x2*eps**2+x4*eps**4)/2+(x2*eps**2)**2/24
eq=sp.expand(lhs-prod)
s2=sp.solve(eq.coeff(eps,2),x2)[0]
eq4=eq.coeff(eps,4).subs(x2,s2)
s4=sp.factor(sp.expand(sp.solve(eq4,x4)[0]))
K2=k1**2+k2**2+k3**2
pred=-nu**2*K2/12+nu*k1*k2*k3/4-(k1**2*k2**2+k1**2*k3**2+k2**2*k3**2)/48-r_*(nu**2+K2/4)/12-sp.Rational(7,960)*r_**2
OUT['x2']=str(sp.expand(s2)); OUT['x4']=str(sp.expand(s4)); OUT['x4_minus_pred']=str(sp.simplify(sp.expand(s4)-sp.expand(pred)))
# numeric check of x4
def omega_exact(kv,nuv,xi):
    ps=[0.5*(a*kv[0]+b*kv[1]+c*kv[2])-nuv for a,b,c in ss]
    return np.arccos(np.mean(np.cos(ps))*Theta(xi))
kv=np.array([.3,-.2,.5]);xv=rng.normal(size=8);xv=xv/np.sqrt(xv@xv)*0.5
res=[]
for e in (0.4,0.2,0.1):
    w=omega_exact(kv*e,0.35*e,xv*e); rr=(xv@xv)*e*e
    num=lambda ex: float(ex.subs({k1:kv[0]*e,k2:kv[1]*e,k3:kv[2]*e,nu:0.35*e,r_:rr}))
    ser=num(sp.expand(s2))+num(sp.expand(s4))
    res.append((e,float(w*w),ser,float(w*w-ser)))
OUT['x4_numcheck_(eps,w2,series,diff)']=res
# light speed check: c^2 = w0 cot w0 /4, cos w0 = Theta cos nu
def c2_num(xi,nuv,h=1e-4):
    w0=omega_exact([0,0,0],nuv,xi); w1=omega_exact([h,0,0],nuv,xi)
    return float((w1**2-w0**2)/h**2), float(w0/np.tan(w0)/4)
OUT['c2_check']=[c2_num(xv*0.8,0.0),c2_num(xv*0.8,0.3)]
# ---- Part 3a: classes
# simple-root coordinates
Binv=np.linalg.inv(Bo)
D=np.rint(E@Binv).astype(int); Cart=np.rint(Bo@Bo.T).astype(int)
Mdc=D@Cart   # e.v = Mdc @ c   (c integer coords of v)
Toda=[1,2*np.cos(np.pi/5),2*np.cos(np.pi/30)]
m2=Toda[1]; Toda+= [2*m2*np.cos(7*np.pi/30),2*m2*np.cos(2*np.pi/15),2*m2*np.cos(np.pi/30),4*m2*np.cos(np.pi/5)*np.cos(7*np.pi/30),4*m2*np.cos(np.pi/5)*np.cos(2*np.pi/15)]
Toda=np.array(Toda); OUT['Toda']=[float(t) for t in Toda]
def classes(N):
    vals={}
    cs=np.array(list(itertools.product(range(N),repeat=8)),dtype=np.int8) if N<=3 else None
    cosN=np.cos(2*np.pi*np.arange(N)/N)
    if N<=3:
        r=(cs.astype(np.int32)@Mdc.T)%N
        th=cosN[r].mean(axis=1)
        return th
    # N=5: chunk
    out=[]
    base=np.array(list(itertools.product(range(N),repeat=4)),dtype=np.int32)
    for hi in itertools.product(range(N),repeat=4):
        part=np.array(hi,dtype=np.int32)@Mdc[:,4:].T
        r=(base@Mdc[:,:4].T+part)%N
        out.append(cosN[r].mean(axis=1))
    return np.concatenate(out)
def table(th):
    key=np.round(th,10); u,cnt=np.unique(key,return_counts=True)
    return [(float(x),int(c)) for x,c in zip(u,cnt)]
ratio_report={}
def toda_match(vals,tol=1e-3):
    # all pairwise ratios (larger/smaller) among positive values vs Toda m_j/m_i, j>i
    tr=[(i+1,j+1,Toda[j]/Toda[i]) for i in range(8) for j in range(i+1,8)]
    hits=[];tot=0
    for a in range(len(vals)):
        for b in range(a+1,len(vals)):
            x,y=sorted((vals[a],vals[b]));
            if x<=1e-12: continue
            tot+=1;rt=y/x
            for i,j,t in tr:
                if abs(rt/t-1)<tol: hits.append((a,b,float(rt),i,j))
    # chance rate: fraction of log-interval covered by 28 targets of width 2*tol (rough)
    return dict(n_pairs=tot,hits=hits,toda_pairs=28,chance_per_pair_approx=float(28*2*tol/ np.log(10)*0+ 28*2*tol/3.0))
for N in (2,3,5):
    th=classes(N); tab=table(th)
    entries=[]
    for v,c in tab:
        t=float(np.arccos(np.clip(v,-1,1)))
        entries.append(dict(Theta=v,mult=c,theta=t,two_sin_half=float(2*np.sin(t/2)),sqrt_1mTheta=float(np.sqrt(1-v))))
    OUT[f'N{N}']=dict(n_classes=int(len(th)),n_distinct=len(tab),table=entries,sum_check=float(np.sum(th)))
    for meas in ('theta','two_sin_half','sqrt_1mTheta'):
        vals=sorted(set(round(e[meas],9) for e in entries if e[meas]>1e-9))
        OUT[f'N{N}']['toda_'+meas]=toda_match(vals)|dict(n_values=len(vals))
# N=30 on small-norm orbits (minimal vectors of norm n)
rowsN30=[]
reps={'norm2':E[0],'norm4':np.array([1,1,1,1,0,0,0,0.]),'norm4b':np.array([2,0,0,0,0,0,0,0.]),'norm6':np.array([1,1,1,1,1,1,0,0.]),'norm6b':np.array([2,1,1,0,0,0,0,0.]),'norm8a':np.array([2,2,0,0,0,0,0,0.]),'norm8b':np.ones(8)}
for k,v in reps.items():
    # check in lattice: D8 even or spinor coset
    nrm=float(v@v)
    xi=2*np.pi/30*v
    t=Theta(xi); rowsN30.append(dict(rep=k,norm=nrm,Theta=float(t),theta=float(np.arccos(t)),two_sin_half=float(2*np.sin(np.arccos(t)/2))))
OUT['N30_small_orbits']=rowsN30
# ---- Part 3b: graph on 240 roots
A1=(np.abs(G-1)<1e-9).astype(float)
w,V=np.linalg.eigh(A1)
u,c=np.unique(np.round(w,8),return_counts=True)
OUT['graph56']=[(float(a),int(b),float(a/56),float(np.arccos(a/56)),float(2*np.sin(np.arccos(a/56)/2))) for a,b in zip(u,c)]
# also alternative normalised convolution-by-all-roots operator (1/240)sum_e T_e on Z[roots]? (adjacency of e.e'=any) skip
th=[np.arccos(a/56) for a,b in zip(u,c)]
for meas,f in (('theta',lambda t:t),('2sin',lambda t:2*np.sin(t/2)),('sqrt1m',lambda t:np.sqrt(1-np.cos(t)))):
    vals=sorted(set(round(float(f(t)),9) for t in th if f(t)>1e-9))
    OUT['graph56_toda_'+meas]=toda_match(vals,1e-3)|dict(vals=vals)
# ---- Part 5: shell
shell=[]
for e in (0.2,0.1,0.05):
    kv=np.array([.3,-.2,.5])*e; xv=rng.normal(size=8);xv=xv/np.sqrt(xv@xv)*0.4*e
    k2=kv@kv+xv@xv
    nus=np.sqrt(0.75*k2)  # (4/3) nu^2 = k^2+|xi|^2
    w=omega_exact(kv,nus,xv)
    shell.append((e,float(w),float(np.sqrt(k2)),float(w/np.sqrt(k2))))
OUT['shell_w_over_|(k,xi)|']=shell
# 12D dual form check: Gram of E12 part: Q*(p)=|k|^2-(4/3)nu^2 with p_i=k.s_i-nu
Gm=sp.eye(4)-sp.ones(4,4); Ninv=Gm.inv()
pv=sp.Matrix(pp); OUT['Qstar']=str(sp.simplify((pv.T*Ninv*pv)[0]))
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(OUT,indent=1,default=str))
