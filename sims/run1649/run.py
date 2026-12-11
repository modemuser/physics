import numpy as np, sympy as sp, itertools, json
from scipy.linalg import expm
np.set_printoptions(precision=5,suppress=True,linewidth=170)
OUT={}
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
eps=np.zeros((3,3,3))
for a,b,c in itertools.permutations(range(3)): eps[a,b,c]=np.linalg.det(np.eye(3)[[a,b,c]])
S=[-1j*eps[a] for a in range(3)]
def Mh(q,a,gen): return expm(1j*q[a]*gen[a]/2)
def prod(q,order,gen):  # order = axes in the order APPLIED (first applied first): matrix = M_last ... M_first
    U=np.eye(gen[0].shape[0],dtype=complex)
    for a in order: U=Mh(q,a,gen)@U
    return U
def Uw(q,order=(0,1,2)): return prod(q,order,sig)       # zyx matrix = x applied first
def Uv(k,order=(0,1,2)): return prod(k/1.0*1,order,S) if False else expm(1j*k[order[2]]*S[order[2]]/2)@expm(1j*k[order[1]]*S[order[1]]/2)@expm(1j*k[order[0]]*S[order[0]]/2)
def Ew(U): return abs(np.angle(np.linalg.eigvals(U))).max()   # |E| of an SU(2) element
def E0(q):  # closed form for zyx
    c=np.cos(q/2); s=np.sin(q/2); return np.arccos(np.clip(c[0]*c[1]*c[2]-s[0]*s[1]*s[2],-1,1))
rng=np.random.default_rng(5)
# ---------- 1. exact statement
err=0
for _ in range(100):
    q=rng.uniform(-2,2,3); err=max(err,abs(Ew(Uw(q))-E0(q)))
OUT['E_closed_form_err']=err
# orders: all six; E(order) vs E0 with q permuted/sign
res={}
for o in itertools.permutations(range(3)):
    q=rng.uniform(-1,1,3)*0.2
    e=Ew(Uw(q,o)); par=int(np.linalg.det(np.eye(3)[list(o)]))
    # even permutation (x y z cyclic) equals E0(q)? odd equals E0(-q)
    res[str(o)]=dict(parity=par,err_vs_E0_q=float(abs(e-E0(q))),err_vs_E0_minus_q=float(abs(e-E0(-q))))
OUT['six_orders']=res
# symbolic series
t=sp.symbols('t',positive=True); qs=sp.symbols('qx qy qz',real=True)
y=sp.symbols('y'); uy=sp.series(sp.acos(1-y)**2,y,0,5).removeO()
def phi2_series(s_expr,order=6):
    yy=sp.series(1-s_expr,t,0,order+1).removeO()
    return sp.expand(sp.series(sp.expand(uy.subs(y,yy)),t,0,order+1).removeO())
# quaternion-style symbolic: SU(2) matrices
sg=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.Matrix([[1,0],[0,-1]])]
def Msym(a,frac=1): 
    ang=qs[a]*t*frac/2
    return sp.cos(ang)*sp.eye(2)+sp.I*sp.sin(ang)*sg[a]
def sym_prod(seq): # seq applied in order (first first)
    U=sp.eye(2)
    for (a,fr) in seq: U=Msym(a,fr)*U
    return U
def half_tr(U): return sp.simplify(sp.re(sp.expand((U[0,0]+U[1,1])/2))) if False else sp.expand((U[0,0]+U[1,1])/2)
def ser_E2(seq,ticks=1,order=6):
    U=sym_prod(seq); s=sp.expand(sp.simplify(half_tr(U)))
    s=sp.series(s,t,0,order+1).removeO()
    p2=phi2_series(s,order)      # phi^2 for ticks ticks
    return sp.collect(sp.expand(p2/ticks**2),t)
seqs={'zyx (x first)':[(0,1),(1,1),(2,1)],'xyz (z first)':[(2,1),(1,1),(0,1)],
 'palindrome 2 ticks zyx then xyz':[(0,1),(1,1),(2,1),(2,1),(1,1),(0,1)],
 'Strang 1 tick z/2 y/2 x y/2 z/2':[(2,.5),(1,.5),(0,1),(1,.5),(2,.5)]}
ser={}
for name,seq in seqs.items():
    ticks=2 if 'palin' in name else 1
    ser[name]=str(ser_E2(seq,ticks)); print(name,'  E^2 per tick =',ser[name])
OUT['E2_series_per_tick (q-> t q)']=ser
# ---------- 2. relative speeds of the two polarisations (real-field, F and Ftilde)
def bands_vec(k):
    ph=np.angle(np.linalg.eigvals(Uvec(k)));return np.sort(ph)
def Uvec(k,order=(0,1,2)): return Uv(k,order)
rows=[]
for n in ([1,1,1],[1,2,3],[1,1,0],[1,0,0],[1,-1,1],[2,1,-1]):
    n=np.array(n,float); n/=np.linalg.norm(n)
    for kk in (0.4,0.1,0.025):
        k=kk*n; q=k/2
        wR=2*E0(q); wL=2*E0(-q)      # positive-frequency branch at +k of F and of Ftilde=conj(F(-k))
        pf=n[0]*n[1]*n[2]
        # numerical check from the 3x3 vector walk: +branch at k (R) ; -branch at -k conj (L)
        phk=np.sort(np.angle(np.linalg.eigvals(Uvec(k)))); phmk=np.sort(np.angle(np.linalg.eigvals(Uvec(-k))))
        wR_n=phk[-1]; wL_n=-phmk[0]
        # group velocity along n (finite difference in |k|)
        h=1e-5*kk
        gR=(2*E0((kk+h)*n/2)-2*E0((kk-h)*n/2))/(2*h); gL=(2*E0(-(kk+h)*n/2)-2*E0(-(kk-h)*n/2))/(2*h)
        rows.append(dict(n=list(map(float,n)),k=kk,rel_phase_split=(wR-wL)/((wR+wL)/2),pred_k_nxnynz_over_2=kk*pf/2,
                         num_check=(wR_n-wL_n)/((wR_n+wL_n)/2),rel_group_split=(gR-gL)/((gR+gL)/2),pred_group_k_nxnynz=kk*pf, cphase_mean=(wR+wL)/2/kk, cgroup_mean=(gR+gL)/2))
OUT['polarisation_split']=rows
for r in rows: print({k:(np.round(v,6) if not isinstance(v,list) else np.round(v,3)) for k,v in r.items()})
# 6-comp real-field walk diag(U(k), conj U(-k)) : reality
k=np.array([.3,.2,.5]); Ut=np.conj(Uvec(-k))
OUT['real_field_branches_k']=dict(F=list(np.sort(np.angle(np.linalg.eigvals(Uvec(k)))).round(6)),Ftilde=list(np.sort(np.angle(np.linalg.eigvals(Ut))).round(6)))
# ---------- 3. order/hand: palindromic exact dispersion numerically; evenness
ev=[]
for _ in range(200):
    q=rng.uniform(-2.5,2.5,3)
    U2=Uw(q,(0,1,2))@Uw(q,(2,1,0)); U2b=Uw(q,(2,1,0))@Uw(q,(0,1,2))
    Ustr=prod_q=None
    ev.append((abs(Ew(U2)-Ew(Uw(-q,(0,1,2))@Uw(-q,(2,1,0)))),abs(Ew(U2)-Ew(U2b)),abs(Ew(Uw(q))-Ew(Uw(-q)))))
ev=np.array(ev); OUT['palindrome_evenness_max']=float(ev[:,0].max()); OUT['palin_two_orders_equal']=float(ev[:,1].max()); OUT['single_walk_odd_max']=float(ev[:,2].max())
print('palindrome even in q: max |E2(q)-E2(-q)|',ev[:,0].max(),' two palindromes same spectrum',ev[:,1].max(),' single walk |E(q)-E(-q)| max',ev[:,2].max())
# isotropy + speeds of palindrome: E per tick along directions at small k
def Ep(q): return Ew(Uw(q,(0,1,2))@Uw(q,(2,1,0)))/2
sp_=[]
for _ in range(8):
    n=rng.normal(size=3); n/=np.linalg.norm(n); k=1e-3
    sp_.append(Ep(k*n)/(k)); 
OUT['palindrome_speed_over_q']=sp_
# ---------- 4. opposite-hand pair
def pair_phases(q,orderA=(0,1,2),orderB=(2,1,0)):
    return np.sort(np.angle(np.linalg.eigvals(np.kron(Uw(q,orderA),Uw(q,orderB)))))
q=np.array([.3,.2,.5])*.5
OUT['pair_same_hand_phases']=list(pair_phases(q,(0,1,2),(0,1,2)).round(6)); OUT['pair_opposite_hand_phases']=list(pair_phases(q).round(6))
OUT['pair_pred']=dict(E=float(E0(q)),Emq=float(E0(-q)))
print('same-hand',OUT['pair_same_hand_phases'],'opposite',OUT['pair_opposite_hand_phases'],'E(q),E(-q)=',OUT['pair_pred'])
# fit series of E(q)+E(-q) and E(q)-E(-q) 
Eq_s=sp.symbols('E')
def Esq(sg):  # E^2 series for zyx in t: q^2/4 + sg*qxqyqz t^3/4 - Q4/48
    q2=sum(x**2 for x in qs); c3=qs[0]*qs[1]*qs[2]; Q4=qs[0]**2*qs[1]**2+qs[0]**2*qs[2]**2+qs[1]**2*qs[2]**2
    return q2*t**2/4+sg*c3*t**3/4-Q4*t**4/48
# from sympy zyx series (check coefficient): 
print(ser['zyx (x first)'])
# ---------- 5. massive 4-component variants:  U = R(mu) diag(W1,W2)
def Rmix(mu): return np.kron(expm(1j*mu*np.array([[0,1],[1,0]])),np.eye(2))
def massive(q,mu,W2order,inv2):
    W1=Uw(q,(0,1,2)); W2=Uw(q,W2order); 
    if inv2: W2=np.linalg.inv(W2)
    Z=np.zeros((2,2)); D=np.block([[W1,Z],[Z,W2]]); return Rmix(mu)@D
def bandsE(U): 
    ph=np.angle(np.linalg.eigvals(U)); return np.sort(ph)
tab={}
for name,(o2,inv) in {'chi2=inverse of same product (Lean weylInv)':((0,1,2),True),'chi2=reversed order':((2,1,0),False),'chi2=inverse of reversed order':((2,1,0),True),'chi2=same walk':((0,1,2),False)}.items():
    out=[]
    for mu in (0.0,0.5):
        n=np.array([1,1,1])/np.sqrt(3)
        for kk in (0.2,0.1,0.05):
            q=kk*n/2
            a=bandsE(massive(q,mu,o2,inv)); b=bandsE(massive(-q,mu,o2,inv))
            # spectrum odd part: sorted phases difference at q vs -q, as fraction of spread above mu
            out.append(dict(mu=mu,k=kk,asym=float(np.abs(a-b).max()),phases=list(a.round(6))))
    tab[name]=out
OUT['massive_variants']=tab
for nme,o in tab.items():
    print(nme); [print('  ',r['mu'],r['k'],'asym',r['asym']) for r in o]
# ---------- 6. relation to the net law
def net_cos(k,nu): 
    c=np.cos(k/2); s=np.sin(k/2); return c[0]*c[1]*c[2]*np.cos(nu)-s[0]*s[1]*s[2]*np.sin(nu)
mx=0
for _ in range(300):
    k=rng.uniform(-2,2,3)
    cW=np.cos(E0(k))        # Weyl at q=k : ccc - sss
    mx=max(mx,abs(cW-np.sqrt(2)*net_cos(k,np.pi/4)))
OUT['cosEW_minus_sqrt2_cos_omega_net_nu_pi4_max']=mx
# is there a constant nu s.t. net(nu)==Weyl? best fit
ks=rng.uniform(-1.5,1.5,(400,3)); cw=np.array([np.cos(E0(k)) for k in ks])
best=min(((np.abs(cw-np.array([net_cos(k,nu) for k in ks])).max(),nu) for nu in np.linspace(-1.6,1.6,641)))
OUT['best_const_nu_match']=best; print('sqrt2 relation err',mx,' best constant nu (err,nu)',best)
# net at nu=0 vs Strang etc
ds=[]
for _ in range(200):
    q=rng.uniform(-1.5,1.5,3)
    # 2-tick palindromic phi2/2 vs net nu=0 arccos(ccc(k)) with k=q
    ds.append((np.cos(Ew(Uw(q)@Uw(q,(2,1,0)))), np.cos(2*E0(q))))
OUT['note']='see lab_notes'
json.dump(OUT,open('<local-path>','w'),indent=1,default=float)
