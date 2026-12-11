"""Run 1672 T6 (+T5 numbers): lattice corrections to bending, Shapiro and perihelion; horizon places and entropy."""
import numpy as np, sympy as sp, json
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
OUT={}
kx,ky,kz,t=sp.symbols('kx ky kz t',real=True)
# ---------- multipliers m_bend = f f_perp perp / f_x^2 (group direction), shapiro = c/f_x, for f = omega(k)
def mult(f,sub_axis,kk):
    fx=sp.diff(f,kx); fyy=sp.diff(f,ky,2)
    ax={ky:0,kz:0}
    fv=f.subs(ax); fxv=fx.subs(ax); fyyv=fyy.subs(ax)
    mb=sp.simplify(fv*fyyv/fxv**2); 
    c=sp.limit(fxv.subs(kx,t),t,0)
    sh=sp.simplify(c/fxv)
    return mb,sh,c
# Grover 2D mobile band
fG=sp.acos((sp.cos(kx)+sp.cos(ky))/2)
mbG,shG,cG=mult(fG,None,None)
serG_b=sp.series(mbG.subs(kx,t),t,0,4).removeO(); serG_s=sp.series(shG.subs(kx,t),t,0,4).removeO()
OUT['grover_2D_axis']=dict(c=str(cG),bend_multiplier_series=str(serG_b),shapiro_multiplier_series=str(serG_s))
# 3D BCC cos w = (1/4) sum cos(k.s_i), s = (+-1/2,+-1/2,+-1/2), four independent
import itertools
ss=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]
fB=sp.acos(sum(sp.cos((a*kx+b_*ky+c_*kz)/2) for a,b_,c_ in ss)/4)
mbB,shB,cB=mult(fB,None,None)
OUT['bcc_3D_axis100']=dict(c=str(cB),bend_multiplier=str(mbB),shapiro_multiplier=str(shB),note='along [100] the cos-form is exactly linear: no dispersion')
# along [111]: k=(q,q,q)/sqrt3 ; group direction multiplier via numeric derivatives
def num_mult111(q):
    h=1e-4
    def f(v): 
        return float(np.arccos(sum(np.cos((a*v[0]+b_*v[1]+c_*v[2])/2) for a,b_,c_ in ss)/4))
    n=np.array([1,1,1])/np.sqrt(3); e1=np.array([1,-1,0])/np.sqrt(2)
    k=q*n
    fx=(f(k+h*n)-f(k-h*n))/(2*h)
    fpp=(f(k+h*e1)-2*f(k)+f(k-h*e1))/h**2
    c=0.5*np.sqrt(3)/np.sqrt(3)  # placeholder, replaced below
    return f(k),fx,fpp
rows=[]
# small-k speed along 111
q=1e-3; f0,fx0,fpp0=num_mult111(q); c111=fx0
for q in [0.2,0.5,1.0]:
    f0,fx,fpp=num_mult111(q); rows.append(dict(q=q,bend_mult=f0*fpp/fx**2,shapiro_mult=c111/fx))
OUT['bcc_3D_axis111']=rows
# ---------- ray test of the Grover multiplier: small M, imposed 1/r, lattice H vs continuum
EPS=4.0
def rays(kk,M=0.03,b=60.0,lattice=True,T=40000):
    c=1/np.sqrt(2)
    def Dr(x,y):
        U=M/np.sqrt(x**2+y**2+EPS**2); N=(2-U)/(2+U); ps=1+U/2; return ps**2/N      # per unit SC
    def rhs(tt,Y):
        x,y,kx_,ky_=Y; eh=1e-5
        if lattice:
            cc=(np.cos(kx_)+np.cos(ky_))/2; om=np.arccos(cc); sn=np.sqrt(1-cc**2); a=np.sin(kx_)/(2*sn); bb=np.sin(ky_)/(2*sn)
        else:
            kk_=np.hypot(kx_,ky_); om=c*kk_; a=c*kx_/kk_; bb=c*ky_/kk_
        D=Dr(x,y); dDx=(Dr(x+eh,y)-Dr(x-eh,y))/(2*eh); dDy=(Dr(x,y+eh)-Dr(x,y-eh))/(2*eh)
        return [a/D,bb/D,om*dDx/D**2,om*dDy/D**2]
    ev=lambda tt,Y: Y[0]-1500.0; ev.terminal=True
    sol=solve_ivp(rhs,[0,T],[-1500.0,b,kk,0.0],rtol=1e-12,atol=1e-12,method='DOP853',events=ev)
    Y=sol.y[:,-1]; 
    if lattice:
        cc=(np.cos(Y[2])+np.cos(Y[3]))/2; sn=np.sqrt(1-cc**2); gx=np.sin(Y[2])/(2*sn); gy=np.sin(Y[3])/(2*sn)
    else:
        gx,gy=Y[2],Y[3]
    return np.arctan2(gy,gx)
M=0.03;b=60.0
a1=4*M*b/(b**2+EPS**2)          # K = 2, first order, light: 2 x (2 M b/(b^2+eps^2))
rr=[]
for kk in [0.05,0.5,1.0,1.5]:
    al=rays(kk,M,b,True); ac=rays(kk,M,b,False)
    rr.append(dict(k=kk,angle_lattice=al,angle_cont=ac,ratio_to_first_order_K2=al/(-a1),ratio_cont_to_first_order=ac/(-a1),
                   formula_mult=float(mbG.subs(kx,kk))))
    print(rr[-1],flush=True)
OUT['grover_rays']=rr
# ---------- perihelion with the lattice node law at finite theta (isotropic proxy): advance / Einstein vs m
r,pr,Lz,m,Mp=sp.symbols('r pr L m M',positive=True)
Uu=Mp/r; Nn=(2-Uu)/(2+Uu); ps=1+Uu/2
k2=pr**2+Lz**2/r**2
th=m*ps**2; D=ps**2/Nn
H=sp.acos(sp.cos(th)*sp.cos(sp.sqrt(k2)))/D
f=sp.lambdify((r,pr,Lz,m,Mp),[H,sp.diff(H,pr),sp.diff(H,Lz),sp.diff(H,r)],'numpy')
def advance(f,M,p,e,mm,norb=3):
    rp=p/(1+e); ra=p/(1-e)
    g=lambda L: f(rp,0.0,L,mm,M)[0]-f(ra,0.0,L,mm,M)[0]
    L0=mm*np.sqrt(M*p)
    # use small scan then brentq for the root
    Ls=np.linspace(0.3*L0,3*L0,400); gv=[g(L) for L in Ls]
    for i in range(len(Ls)-1):
        if gv[i]*gv[i+1]<0: Lsol=brentq(g,Ls[i],Ls[i+1],xtol=1e-15,rtol=1e-14); break
    def rhs(tt,y):
        rr_,ph,pp=y; H_,dp,dL,dr=f(rr_,pp,Lsol,mm,M); return [dp,dL,-dr]
    ev=lambda tt,y: y[2]; ev.direction=1
    Tm=2*np.pi*np.sqrt(((rp+ra)/2)**3/M)*(norb+0.5)*1.5/ (1.0)
    sol=solve_ivp(rhs,[0,Tm],[ra,0.0,0.0],events=ev,rtol=1e-13,atol=1e-13*ra,method='DOP853')
    phs=np.array([y[1] for y in sol.y_events[0]]); tt=np.array(sol.t_events[0]); phs=phs[phs>1]; tt=tt[-len(phs):]
    d=np.diff(phs)-2*np.pi
    per=np.diff(tt)
    return d.mean(),per.mean(),rp,ra
M=1.0; p=2000.0; e=0.3; rows=[]
for mm in [0.05,0.2,0.4,0.7,1.0]:
    adv,per,rp,ra=advance(f,M,p,e,mm)
    pp=2*rp*ra/(rp+ra); Ein=6*np.pi*M/pp; a_=(rp+ra)/2; Kep=2*np.pi*np.sqrt(a_**3/M)
    th0=mm; tc=th0/np.tan(th0)
    rows.append(dict(m=mm,theta0=th0,theta_cot_theta=tc,adv_over_einstein=adv/Ein,period_over_kepler=per/Kep,kepler_pred=1/np.sqrt(tc)))
    print(rows[-1],flush=True)
OUT['perihelion_lattice']=rows
# ---------- T5 numbers
G0=1.3932039297
three=3*G0-1
m_max_over_T=1/(2*three); M_max=6/(np.pi*three)
S_coef=np.pi**3/12*(24*m_max_over_T/np.pi)**2   # S = (pi^3/12) M_ax^2 T/W ; M_ax = 24 m/(pi T) in run 1652's convention
S_coef_direct=3.728919
T_over_W=1/m_max_over_T
S_sat=S_coef_direct*T_over_W
Rs=2*M_max   # areal radius at the isotropic horizon: R = r psi^2 = (M/2)*4 = 2M
A=4*np.pi*Rs**2
OUT['T5']=dict(G0=G0,m_max_over_T=m_max_over_T,M_max=M_max,T_over_W_saturated=T_over_W,S_coefficient_T_over_W=S_coef_direct,S_saturated_nats=S_sat,S_saturated_bits=S_sat/np.log(2),
   psi_horizon=2.0,places_per_link_at_horizon=4,links_per_place=8,
   places_on_8_links={'8x4=32':32,'8x3=24 (interior only)':24,'8x5=40 (both ends)':40},
   nats_per_place={'32':S_sat/32,'24':S_sat/24,'40':S_sat/40},bits_per_place_32=S_sat/np.log(2)/32,
   areal_radius_R_over_cube=Rs,area_A=A,A_over_G_check=A/ (S_coef_direct*0+1),
   S_equals_A_over_4G_with_G=(A/(4*S_sat)),G_implied_by_S_eq_A_over_4G=A/(4*S_sat),
   G_from_run1648_48_over_pi2_W_over_T=(48/np.pi**2)*m_max_over_T,
   area_over_site_face=A/(1/np.sqrt(3)),note='A/(1/sqrt3): sites a unit volume 1/2 over nn spacing sqrt3/2 gives area per site 1/sqrt3')
print(json.dumps(OUT['T5'],indent=1))
json.dump(OUT,open('<local-path>','w'),indent=1,default=float)
