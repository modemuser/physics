import numpy as np, sympy as sp, json, itertools, sys
from scipy.spatial import ConvexHull
R={}
# ---------- 1 exact forms
a=sp.symbols('a1:5'); 
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
s=[sp.Matrix(e)/2 for e in eps]
T=sum(a); x=sum((a[i]*s[i] for i in range(4)),sp.zeros(3,1))
x2=sp.expand((x.T*x)[0])
Q_E=sp.expand(sum(ai**2 for ai in a)-T**2)
chk1=sp.simplify(Q_E-(x2-sp.Rational(3,4)*T**2))
Q_W=sp.expand(-sp.Rational(1,4)*T**2+x2)
chk2=sp.simplify(Q_W-(sum(ai**2 for ai in a)-T**2/2))
chk3=sp.simplify(Q_W-(Q_E+T**2/2))
chk4=sp.simplify(sum(ai**2 for ai in a)-(x2+T**2/4))
J=sp.ones(4,4); I4=sp.eye(4)
GE=I4-J; GW=I4-J/2; S=J/2-I4
gram_from_s=sp.Matrix(4,4,lambda i,j: -sp.Rational(1,4)+ (s[i].T*s[j])[0])
R['forms']=dict(Q_E_minus_formula=str(chk1),Q_W_minus_sumsq_minus_T2half=str(chk2),QW_minus_QE_minus_T2half=str(chk3),
  sumsq_minus_x2_minus_T2over4=str(chk4),G_W_from_s_equals_1_minus_J_half=bool(gram_from_s==GW),
  G_W_equals_minus_S=bool(GW==-S),G_W_sq_is_1=bool(GW*GW==I4),S_sq=bool(S*S==I4),
  S_isometry_of_GE=bool(S.T*GE*S==GE),S_isometry_of_GW=bool(S.T*GW*S==GW),
  GW_equals_half_GE_plus_half_identity=bool(GW==GE/2+I4/2),
  det_GE=int(GE.det()),det_GW=str(GW.det()),
  sum_s_a_s_b=str(sum((s[i]*s[i].T for i in range(4)),sp.zeros(3,3))),
  v_E=str(sp.sqrt(sp.Rational(3,4))),c_walk='1/2')
# T_d isotropy of x: Q_E depends on T,|x| only: done by formula.
# E8-link relation: Euclid = Q_E + T^2 ; (x.w)=-3T
# ---------- 2 general d
def simplex(d,sigma):
    # q=d+1 vectors in R^d, sum 0, s_i.s_j=-sigma/d, |s|^2=sigma
    q=d+1
    E=np.eye(q)-np.ones((q,q))/q
    w,v=np.linalg.eigh(E); idx=np.argsort(-w)[:d]
    B=v[:,idx]*np.sqrt(sigma*q/d)   # rows = s_i
    return B
def omega_gen(k,B):
    F=np.mean(np.cos(B@k)); return np.arccos(F)
gen={}
for d in (1,2,3,4,5):
    sig=3/4 if d==3 else 1.0
    B=simplex(d,sig); q=d+1
    gram=B@B.T
    M2=B.T@B/q  # (1/q) sum s s^T
    c2_pred=sig/d
    k=np.zeros(d);k[0]=1e-3
    cnum=omega_gen(k,B)/1e-3
    # also direction (111..)
    k2=np.ones(d)/np.sqrt(d)*1e-3
    cnum2=omega_gen(k2,B)/1e-3
    # hull of +-s_i: inradius/circumradius
    P=np.vstack([B,-B]) if d>1 else np.vstack([B,-B])
    if d==1: inr=circ=abs(B[0,0])
    else:
        h=ConvexHull(P); inr=min(-h.equations[:,-1]); circ=max(np.linalg.norm(P,axis=1))
    gen[d]=dict(sigma=sig,speed_of_link=float(np.sqrt(sig)),c_pred=float(np.sqrt(c2_pred)),c_numeric_axis=float(cnum),c_numeric_diag=float(cnum2),
        ratio_link_over_c=float(np.sqrt(sig)/cnum),sqrt_d=float(np.sqrt(d)),isotropic_second_moment_err=float(np.abs(M2-(sig/d)*np.eye(d)).max()),
        hull_inradius=float(inr),hull_circumradius=float(circ),links_gram_offdiag=float(gram[0,1]) if d>0 and q>1 else None)
R['general_d']=gen
# ---------- 3 group velocity over zone, tick t, link momenta p_i=k.s_i-nu
S3=np.array([np.array(e)/2 for e in eps],float)
rng=np.random.default_rng(1679)
N=2_000_000
k=rng.uniform(-np.pi,np.pi,(N,3))*2  # k.s_i spans up to 3pi? use p directly instead:
p=rng.uniform(-np.pi,np.pi,(N,4))   # the zone is the torus of p (CRY-566 (3))
F=np.cos(p).mean(1)
om=np.arccos(np.clip(F,-1,1)); sw=np.sin(om)
ok=sw>1e-6
# v_i := d omega / d p_i (derivative w.r.t. each link momentum, 4D) = sin p_i /(4 sin omega)
vi=np.sin(p)/(4*sw[:,None])
L1=np.abs(vi).sum(1); L2=np.sqrt((vi**2).sum(1))
# dictionary: p_i = k.s_i - nu ; k = grad.. v (3D) = sum_i vi s_i ; u = d omega/d nu = -sum vi
v3=vi@S3; u=-vi.sum(1)
R['group_velocity']=dict(samples=int(ok.sum()),max_L2_link_space=float(L2[ok].max()),max_L1_link_space=float(L1[ok].max()),
  max_speed_x=float(np.linalg.norm(v3[ok],axis=1).max()),max_u=float(np.abs(u[ok]).max()),
  max_u2_plus_4v2=float((u**2+4*(v3**2).sum(1))[ok].max()),
  jensen_mean_abs_sin_le_sin_omega_viol=int(((np.abs(np.sin(p)).mean(1))>sw+1e-12)[ok].sum()),
  fraction_speed_above_0p5=float((np.linalg.norm(v3[ok],axis=1)>0.5+1e-9).mean()))
# find where the max is reached; also speed along axis
def vg_k_nu(kv,nu):
    ps=S3@kv-nu; Fv=np.cos(ps).mean(); w=np.arccos(Fv)
    vi_=np.sin(ps)/(4*np.sin(w)); return w,vi_@S3,-vi_.sum()
R['group_velocity']['axis_k=(0.7,0,0)_nu=0']=[float(z) if np.isscalar(z) else list(map(float,z)) for z in vg_k_nu(np.array([.7,0,0]),0.0)]
R['group_velocity']['diag_k=(.3,.3,.3)_nu=0']=[float(z) if np.isscalar(z) else list(map(float,z)) for z in vg_k_nu(np.array([.3,.3,.3]),0.0)]
# far points of the zone: sample with grid maxima of |v3|
best=0;bp=None
for _ in range(200):
    from scipy.optimize import minimize
    p0=rng.uniform(-np.pi,np.pi,4)
    def f(pp):
        Fv=np.cos(pp).mean(); w=np.arccos(np.clip(Fv,-1,1)); 
        if np.sin(w)<1e-9: return 0
        vv=np.sin(pp)/(4*np.sin(w)); return -np.linalg.norm(vv@S3)
    r=minimize(f,p0,method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-12,maxiter=4000))
    if -r.fun>best: best=-r.fun;bp=r.x
R['group_velocity']['optimised_max_speed_x']=float(best)
# ---------- 4 reach: steps +-s_i (8 neighbours), hull after t ticks; forward-only tetra
def hullinfo(P):
    h=ConvexHull(P); return float(min(-h.equations[:,-1])),float(max(np.linalg.norm(P,axis=1)))
P8=np.vstack([S3,-S3])
inr8,circ8=hullinfo(P8); inr4,circ4=hullinfo(S3)
# reachable set in x after t=6 ticks, exact integer enumeration
def reach(t,steps):
    cur={(0,0,0)}
    st=[tuple(int(2*c) for c in v) for v in steps]  # in half units
    for _ in range(t):
        cur={(a+b[0],b_+b[1],c+b[2]) for (a,b_,c) in cur for b in st}
    return cur
t=6
rs=reach(t,np.vstack([S3,-S3]))
pts=np.array(list(rs))/2
inr,circ=hullinfo(pts)
rsf=reach(t,S3) 
ptsf=np.array(list(rsf))/2
inrf,circf=hullinfo(ptsf)
# Is reach with 'stay' options (second-order rule uses p(t-1)) bigger? no: contains hull
R['reach']=dict(cube_steps_inradius=inr8,cube_steps_circumradius=circ8,tetra_inradius=inr4,tetra_circumradius=circ4,
  reach_t6_inradius_per_tick=inr/t,reach_t6_circumradius_per_tick=circ/t,reach_t6_n_points=len(rs),
  forward_only_t6_inradius_per_tick=inrf/t,forward_only_t6_circ_per_tick=circf/t,tetra_inradius_expected=float(np.sqrt(3)/6))
# 4D: hull of +-e_i in R^4 (16-cell)
P16=np.vstack([np.eye(4),-np.eye(4)]); h=ConvexHull(P16)
R['reach']['sixteen_cell_inradius']=float(min(-h.equations[:,-1])); R['reach']['sixteen_cell_circumradius']=1.0
# ---------- 5 real-space 4D leapfrog p(t+1)=2*mean_8nbrs - p(t-1), delta start; radial profile of energy in Euclid |a|
def run4d(tmax=22):
    n=2*tmax+3; c0=tmax+1
    shape=(n,)*4
    p0=np.zeros(shape); p1=np.zeros(shape)
    p0[(c0,)*4]=1.0; p1=p0.copy()  # start at rest: p(1)=p(0)? use p(1)=mean(p0) (half step) 
    def mean8(p):
        m=np.zeros_like(p)
        for ax in range(4):
            m+=np.roll(p,1,ax)+np.roll(p,-1,ax)
        return m/8
    # state p(0)=delta, p(-1)=p(1) => p(1)=mean p(0)
    pm=p0.copy(); pc=mean8(p0)  # p(1)
    pp=p0.copy()
    prev=p0; cur=pc
    out=[]
    idx=np.indices(shape)-c0
    r2=sum(i.astype(float)**2 for i in idx)   # Euclid |a|^2 in link coords
    X=sum(idx[i]*S3[i][0] for i in range(4)); Y=sum(idx[i]*S3[i][1] for i in range(4)); Z=sum(idx[i]*S3[i][2] for i in range(4))
    Tt=idx.sum(0)
    rx=X**2+Y**2+Z**2
    for t in range(1,tmax):
        nxt=2*mean8(cur)-prev; prev,cur=cur,nxt
        if t%3==0 or t==tmax-1:
            e=cur**2
            # radius containing 99% of weight, and where weight peaks (shell average), in |a| and in |x|
            tot=e.sum()
            def r_q(rr,q):
                o=np.argsort(rr.ravel()); cs=np.cumsum(e.ravel()[o])/tot; return float(np.sqrt(rr.ravel()[o][np.searchsorted(cs,q)]))
            rms=float(np.sqrt((e*r2).sum()/tot)); 
            out.append(dict(t=t+1,rms_euclid_over_t=rms/(t+1),r99_euclid_over_t=r_q(r2,0.99)/(t+1),
              rms_x_over_t=float(np.sqrt((e*rx).sum()/tot))/(t+1),r99_x_over_t=r_q(rx,0.99)/(t+1),
              frac_beyond_t_over_2_plus=float(e[r2>(0.5*(t+1)*1.1)**2].sum()/tot),
              rms_T_over_t=float(np.sqrt((e*Tt**2).sum()/tot))/(t+1)))
    return out
R['real_space_4D']=run4d(21)
# ---------- 6 link direction: where in M do moving bodies sit
# family k = 2 nu (1,1,1) (I = 1 exactly): p1 = k.s1 - nu = (3/2)(2 nu)... compute
res=[]
for nu in (0.05,0.1,0.2,0.4):
    kv=2*nu*np.array([1,1,1.]); w,v,uu=vg_k_nu(kv,nu)
    res.append(dict(nu=nu,omega=float(w),v=list(map(float,v)),u=float(uu),I=float(uu**2+4*(v@v)),v_over_s1=float(v[0]/S3[0][0]),
      beta=float(np.linalg.norm(v)/0.5),gamma=float(1/np.sqrt(1-(np.linalg.norm(v)/0.5)**2)),u_pred_1_over_gamma=float(np.sqrt(1-4*(v@v)))))
R['body_on_E12_null_link']=res
# at rest
w,v,uu=vg_k_nu(np.zeros(3),0.3); R['at_rest']=dict(omega=float(w),u=float(uu),v=list(map(float,v)))
# a body whose worldline (dT, dx) per tick with I=1: Q_E per tick^2:
beta=np.linspace(0,0.99,100); 
QE=[ (4*(b*0.5)**2- 0.75*(1-4*(b*.5)**2)) for b in beta]
R['QE_along_free_body_worldline']=dict(formula='Q_E = |dx|^2 - (3/4) dT^2 with dT^2 = dt^2 - 4|dx|^2 on shell => Q_E/dt^2 = 4|v|^2 - 3/4; null at |v| = sqrt3/4 = (sqrt3/2) c, gamma = 2',
   null_speed=float(np.sqrt(3)/4),beta_null=float(np.sqrt(3)/2),gamma=2.0)
# ---------- 7 pairs
pairs={}
for i,j in itertools.combinations(range(4),2):
    ai=np.zeros(4);ai[i]=1;ai[j]=1
    ad=np.zeros(4);ad[i]=1;ad[j]=-1
    Gp=np.array([[1-1 if 0 else 0]])  # unused
    GEn=np.array(GE.tolist(),float); GWn=np.array(GW.tolist(),float)
    sx=S3[i]+S3[j]
    pairs[f'{i+1}{j+1}']=dict(s_i_plus_s_j=list(map(float,sx)),QE_sum=float(ai@GEn@ai),QW_sum=float(ai@GWn@ai),QE_diff=float(ad@GEn@ad),QW_diff=float(ad@GWn@ad),
        det_pair_gram_E=float(np.linalg.det(GEn[np.ix_([i,j],[i,j])])),det_pair_gram_W=float(np.linalg.det(GWn[np.ix_([i,j],[i,j])])))
R['pairs']=pairs
# axis projections: for each axis a, which links move + / -
proj={}
for ax in range(3):
    proj[ax]=dict(plus=[i+1 for i in range(4) if S3[i][ax]>0],minus=[i+1 for i in range(4) if S3[i][ax]<0],
        proj_link_T_and_x=[1,0.5],null_for_c=0.5)
R['axis_projection']=proj
# 4-hop zigzag along axis with zero net T: +e1 +e2 -e3 -e4
z=S3[0]+S3[1]-S3[2]-S3[3]; Tz=1+1-(-1)*0  # T: +1+1-1-1=0
R['zigzag']=dict(x_after_4_ticks=list(map(float,z)),T_after_4=0,speed=float(np.linalg.norm(z)/4))
# angles in (T/2,x) Euclid: link, Q_E null, Q_W null, light
R['angles_from_T_axis_deg']=dict(link=float(np.degrees(np.arctan2(np.sqrt(.75),.5))),QE_null=float(np.degrees(np.arctan(np.sqrt(3)))),QW_null=45.0,walk_light_at_T0=90.0)
json.dump(R,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(R,indent=1,default=str)[:9000])
