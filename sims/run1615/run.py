import numpy as np, sympy as sp, json, itertools
np.set_printoptions(precision=6, suppress=True, linewidth=150)
R = {}
s = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2.0   # tetrahedron s_i
def D4(k): return np.diag(np.exp(1j*(s@k)))
J4 = np.ones((4,4)); S4 = J4/2 - np.eye(4)
def CS(k):
    a,b,c = k/2
    return np.cos(a)*np.cos(b)*np.cos(c), np.sin(a)*np.sin(b)*np.sin(c)
def phases(U):
    return np.sort(np.angle(np.linalg.eigvals(U)))

# ---------- A. exact char poly (sympy) ----------
l = sp.symbols('l'); d = sp.symbols('d1:5'); 
Dm = sp.diag(*d); Sm = sp.ones(4,4)/2 - sp.eye(4)
cp = sp.expand((l*sp.eye(4) - Dm*Sm).det())
e = [sp.Integer(1)] + [sum(sp.prod(c) for c in itertools.combinations(d,m)) for m in range(1,5)]
claim = l**4 + e[1]/2*l**3 + 0*l**2 - e[3]/2*l - e[4]
R['A_charpoly_general_d_matches'] = bool(sp.simplify(cp-sp.expand(claim))==0)
print('A: char poly lambda^4 + e1/2 l^3 - e3/2 l - e4 :', R['A_charpoly_general_d_matches'])

# real form check:  sin w (cos w + C) = S cos w  for all 4 eigenphases
rng = np.random.default_rng(1); mx = 0
for _ in range(200):
    k = rng.uniform(-np.pi,np.pi,3)*2; C,S = CS(k)
    for w in phases(D4(k)@S4):
        mx = max(mx, abs(np.sin(w)*(np.cos(w)+C) - S*np.cos(w)))
R['A_real_form_residual'] = mx; print('A: real form residual', mx)

# ---------- B. small-k of the 4-link walk ----------
eps,u,nx,ny,nz,w = sp.symbols('eps u nx ny nz w')
def Fmassless(ww,kx,ky,kz):
    a,b,c = kx/2,ky/2,kz/2
    return sp.sin(ww)*(sp.cos(ww)+sp.cos(a)*sp.cos(b)*sp.cos(c)) - sp.sin(a)*sp.sin(b)*sp.sin(c)*sp.cos(ww)
# near pi:  w = pi + eps*u,   k = eps*n
F = Fmassless(sp.pi+eps*u, eps*nx, eps*ny, eps*nz)
lead = sp.series(F, eps, 0, 4).removeO()
lead3 = sp.simplify(sp.expand(lead).coeff(eps,3))
print('B: leading eps^3 term near pi:', lead3)
R['B_pi_cluster_leading'] = str(lead3)
# near 0: w = eps^3 v
v = sp.symbols('v')
F0 = Fmassless(eps**3*v, eps*nx, eps*ny, eps*nz)
lead0 = sp.simplify(sp.series(F0, eps, 0, 4).removeO().coeff(eps,3))
print('B: near 0, eps^3 coeff:', lead0, '  -> v =', sp.solve(lead0, v))
# numeric checks along directions
def bands(k): return phases(D4(k)@S4)
def cluster(n, eps_):
    k = eps_*np.array(n)/np.linalg.norm(n); ph = bands(k)
    pi_ = np.sort(np.mod(ph,2*np.pi)-np.pi)  # w - pi for those near pi
    near0 = [p for p in ph if abs(p)<0.5]; 
    return ph
rows = []
for name,n in [('x',(1,0,0)),('xy',(1,1,0)),('xyz',(1,1,1)),('(1,2,3)',(1,2,3)),('(1,1,-1)',(1,1,-1)),('(1,-1,-1)',(1,-1,-1))]:
    n = np.array(n,float); n/=np.linalg.norm(n)
    # cubic roots of 4u^3 - u = nx ny nz   (in |k| units)
    roots = np.sort(np.roots([4,0,-1,-n[0]*n[1]*n[2]]).real)
    eps_=1e-3; ph = bands(eps_*n)
    dev = np.sort(np.mod(ph,2*np.pi)-np.pi)/eps_ ; 
    near0 = np.sort(np.array([p for p in ph if abs(p)<1.0]))
    rows.append(dict(dir=name, nxnynz=float(n[0]*n[1]*n[2]), cubic_roots=roots.tolist(), numeric_u=[float(x) for x in dev if abs(x)<2], w0_over_eps3=float(near0[0]/eps_**3) if len(near0) else None, pred_w0=float(n[0]*n[1]*n[2]/16)))
    print('B:', rows[-1])
R['B_directions'] = rows
# flat band: w=0 exactly on coordinate planes?
mx=0
for _ in range(100):
    k = rng.uniform(-np.pi,np.pi,3)*2; k[rng.integers(3)] = 0
    mx = max(mx, np.min(np.abs(bands(k))))
R['B_zero_band_on_coordinate_planes_min_abs'] = mx; print('B: min |w| on planes kz=0 (should be 0):', mx)
# max group-velocity / speed spread of the three bands at small k
# is there any exactly flat band? variance of each ordered band over BZ
ks = rng.uniform(-np.pi,np.pi,(4000,3))*2
allb = np.array([bands(k) for k in ks]); 
R['B_band_range_per_sorted_band'] = [[float(allb[:,i].min()),float(allb[:,i].max())] for i in range(4)]
print('B: sorted-band ranges', R['B_band_range_per_sorted_band'])
# S=0 relation: cos w = -C on planes -> same as old crystal law up to w -> w+pi
mx=0
for _ in range(100):
    k = rng.uniform(-np.pi,np.pi,3)*2; k[rng.integers(3)] = 0; C,S = CS(k)
    ph = bands(k); target = np.sort(np.arccos(-C)*np.array([1,-1]))
    # eigenphases are 0, pi, +-arccos(-C)
    exp = np.sort(np.array([0,np.pi,np.arccos(-C),-np.arccos(-C)]))
    got = np.sort(np.where(ph>np.pi-1e-9, ph, ph))
    mx = max(mx, np.max(np.abs(np.sort(np.abs(ph))-np.sort(np.abs(exp)))))
R['B_S0_plane_phases_residual'] = mx; print('B: on planes eigenphases = {0, pi, +-arccos(-C)}, resid', mx)

# ---------- C. 8-link old crystal ----------
cor = np.array([[a,b,c] for a in (1,-1) for b in (1,-1) for c in (1,-1)])/2.0
J8 = np.ones((8,8)); S8 = J8/4 - np.eye(8)
opp=[int(np.argmin(np.abs(cor+cor[j]).sum(1))) for j in range(8)]
Pi=np.zeros((8,8))
for j in range(8): Pi[opp[j],j]=1   # a thing sent out along link j arrives on the neighbour's link -j
def U8(k): return np.diag(np.exp(1j*(cor@k)))@Pi@S8
def U8same(k): return np.diag(np.exp(1j*(cor@k)))@S8   # arrival on the same label (directed reading)
mx=0; mxs=0
for _ in range(200):
    k = rng.uniform(-np.pi,np.pi,3)*2; C,S = CS(k)
    ph = phases(U8(k)); 
    # the two sum-band phases: +-arccos(C)
    wt = np.arccos(C)
    mx = max(mx, min(abs(ph-wt)), min(abs(ph+wt)))
print('C: 8-link phases contain +-arccos(C):', mx)
R['C_8link_contains_old_law_resid'] = mx
ph = phases(U8(np.array([.3,.2,.1]))); print('C: 8-link phases at small k', ph)
# eigenvalue content at k=0
print('C: 8-link k=0 phases', np.round(phases(U8(np.zeros(3))),4))
# slope of non-sum bands: are they flat? 
ks = rng.uniform(-np.pi,np.pi,(2000,3))*2
allb = np.array([phases(U8(k)) for k in ks]); print('C: 8-link sorted band ranges', [(round(allb[:,i].min(),3), round(allb[:,i].max(),3)) for i in range(8)])
# number of eigenphases exactly +-pi/0 (flat) : fraction of phases within 1e-9 of 0 or pi
flat = np.mean(np.abs(np.abs(allb)-np.pi)<1e-8) 
R['C_8link_frac_phases_at_pi'] = float(flat); print('C: fraction at pi', flat, ' at 0', np.mean(np.abs(allb)<1e-8))

# old law: wave speed. cos w = C ; series
a,b,c = sp.symbols('a b c'); X,Y,Z = sp.symbols('kx ky kz')
Cs = sp.cos(eps*X/2)*sp.cos(eps*Y/2)*sp.cos(eps*Z/2)
w2 = sp.symbols('w2')
# w^2 from cos w = C : w = arccos(C); series of arccos(C)^2
u_=sp.expand(sp.series(1-Cs,eps,0,7).removeO())
ser=sp.expand(sp.series(2*u_+u_**2/3,eps,0,7).removeO())   # acos(1-u)^2 = 2u + u^2/3 + ...
q2=sp.factor(ser.coeff(eps,2)); q4=sp.factor(ser.coeff(eps,4))
print('C: w^2 =',q2,'*eps^2 +',q4,'*eps^4'); R['C_w2_leading']=str(q2); R['C_w2_quartic']=str(q4)

# ---------- D. body ----------
th = sp.symbols('theta', real=True)
def Sth(theta,q): return (2*np.cos(theta)/q)*np.ones((q,q)) - np.exp(1j*theta)*np.eye(q)
def Ubody4(k,theta): return D4(k)@Sth(theta,4)
def Fbody(E,k,theta):
    C,S = CS(k); mu=np.exp(1j*theta); aa = 0.75-0.25/mu**2
    e1 = 4*C-4j*S; e2 = 2*(np.cos(k[0])+np.cos(k[1])+np.cos(k[2]))
    return 2*np.sin(2*E-theta) + 2*np.imag(aa*e1*np.exp(1j*E)) + np.sin(theta)*e2
mx=0
for _ in range(200):
    k = rng.uniform(-np.pi,np.pi,3)*2; theta = rng.uniform(0.1,2.0)
    for E in phases(Ubody4(k,theta)): mx=max(mx,abs(Fbody(E,k,theta)))
R['D_body_real_law_residual']=mx; print('D: body law 2 sin(2E-th)+2 Im(a e1 e^{iE}) + sin th e2 = 0, resid', mx)
# is cos E = cos th * C satisfied by an eigenphase?
mx=0; mxS0=0
for _ in range(200):
    k = rng.uniform(-np.pi,np.pi,3)*2; theta = rng.uniform(0.1,2.0); C,S=CS(k)
    ph = phases(Ubody4(k,theta)); r = min(abs(np.cos(ph)-np.cos(theta)*C)); mx=max(mx,r)
    k2_=k.copy(); k2_[rng.integers(3)]=0; C2,_=CS(k2_); ph=phases(Ubody4(k2_,theta)); mxS0=max(mxS0,min(abs(np.cos(ph)-np.cos(theta)*C2)))
R['D_cosE_eq_cos_th_C_generic_resid']=mx; R['D_cosE_eq_cos_th_C_on_plane_resid']=mxS0
print('D: min_band |cosE - cos th C|: generic max', mx, ' on coordinate planes', mxS0)
# 8-link body
def Ubody8(k,theta): return np.diag(np.exp(1j*(cor@k)))@Pi@Sth(theta,8)
mx=0
for _ in range(200):
    k = rng.uniform(-np.pi,np.pi,3)*2; theta = rng.uniform(0.1,2.0); C,S=CS(k)
    ph = phases(Ubody8(k,theta)); mx=max(mx,min(abs(np.cos(ph)-np.cos(theta)*C)))
R['D_8link_cosE_eq_cos_th_C_resid']=mx; print('D: 8-link: cosE = cos th C resid', mx)
# k=0 spectrum and small-k mass band of the 4-link body
for theta in (0.3,0.8):
    print('D: k=0 phases theta',theta, phases(Ubody4(np.zeros(3),theta)))
# small-k: E = -theta?  find the band, fit c^2: E^2 = m^2 + c^2 k^2
rows=[]
for theta in (0.05,0.3,0.8,1.2):
  for name,n in [('x',(1,0,0)),('xyz',(1,1,1)),('(1,2,3)',(1,2,3)),('(1,-1,-1)',(1,-1,-1))]:
    n=np.array(n,float); n/=np.linalg.norm(n); eps_=1e-3
    ph = phases(Ubody4(eps_*n,theta)); i=np.argmin(abs(ph+theta)); E=ph[i]   # branch starting at -theta
    c2 = (E**2-theta**2)/eps_**2
    rows.append((theta,name,c2, theta/np.tan(theta)/4))
    print('D: 4-link body branch near -theta: theta=%.2f dir=%s  c^2=(E^2-m^2)/k^2=%.6f   theta*cot(theta)/4=%.6f'%rows[-1])
R['D_c2_rows']=rows
# sympy exact small-k for that branch: E = -theta + x eps^2
E2 = sp.symbols('x'); 
def Fbody_sym(E,kx,ky,kz,theta):
    a,b,c = kx/2,ky/2,kz/2; C = sp.cos(a)*sp.cos(b)*sp.cos(c); S = sp.sin(a)*sp.sin(b)*sp.sin(c)
    ar = sp.Rational(3,4)-sp.cos(2*theta)/4; ai = sp.sin(2*theta)/4
    ReP = 4*C*ar+4*S*ai; ImP = 4*C*ai-4*S*ar
    e2 = 2*(sp.cos(kx)+sp.cos(ky)+sp.cos(kz))
    return 2*sp.sin(2*E-theta) + 2*(ReP*sp.sin(E)+ImP*sp.cos(E)) + sp.sin(theta)*e2
T = sp.symbols('T', positive=True)
Fs = Fbody_sym(-T+E2*eps**2, eps*nx, eps*ny, eps*nz, T)
Fs = sp.series(Fs, eps, 0, 3).removeO()
f2 = sp.simplify(sp.expand(sp.expand_trig(Fs)).coeff(eps,2))
print('D: eps^2 eq:', f2)
sol = sp.solve(f2, E2)
print('D: x =', sol)
R['D_x_solution']=str(sol)
# pi-cluster of the 4-link body at theta != 0: scaling in k
for theta in (0.3,0.8):
    for name,n in [('x',(1,0,0)),('xyz',(1,1,1))]:
        n=np.array(n,float); n/=np.linalg.norm(n)
        out=[]
        for eps_ in (1e-2,1e-3):
            ph=np.angle(np.linalg.eigvals(Ubody4(eps_*n,theta)))
            cl=np.sort(np.mod(ph-(np.pi+theta)+np.pi,2*np.pi)-np.pi)   # offsets from pi+theta
            cl=[x for x in cl if abs(x)<0.5]
            out.append([float(x) for x in cl])
        print('D: pi+theta cluster offsets theta=%.1f dir=%s  eps=1e-2: %s   eps=1e-3: %s'%(theta,name,np.round(out[0],8),np.round(out[1],9)))
        R['D_cluster_%s_%s'%(theta,name)]=out
json.dump(R, open('results.json','w'), indent=1, default=str)
