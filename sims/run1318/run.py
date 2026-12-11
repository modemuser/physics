import numpy as np, json
from scipy.integrate import quad
from scipy.optimize import minimize_scalar, brentq
def H2(p):
    p=np.asarray(p,float)
    with np.errstate(all='ignore'):
        v=-(p*np.log2(p)+(1-p)*np.log2(1-p))
    return np.where((p<=0)|(p>=1),0.0,v)
def h(p): return 2*H2(p)-H2((1-p)**2)      # heat per firing, inputs independent, on-share p
def hs(p):
    # self-fed: inputs (m, r) independent, m=(1-r)/(2-r); heat = H(m)+H(r)-H(out), out on (1-m)(1-r)
    m=(1-p)/(2-p); return H2(m)+H2(p)-H2((1-m)*(1-p))
R={}
R['h_half']=float(h(0.5)); R['check_h0']=2-float(H2(0.25))
res=minimize_scalar(lambda p:-h(p),bounds=(0.01,0.99),method='bounded',options={'xatol':1e-12})
R['pmax']=float(res.x); R['hmax']=float(-res.fun)
R['h_at']={str(p):float(h(p)) for p in [0.001,0.01,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,0.99,0.999,1-1e-6]}
# slope at 1/2
d=1e-6; R['dh_dp_half']=float((h(0.5+d)-h(0.5-d))/(2*d))
# near horizon: h/(2 eps log2(e/eps))
R['near_hor']={str(e):float(h(1-e)/(2*e*np.log2(np.e/e))) for e in [1e-2,1e-4,1e-6,1e-8]}
# as function of u: p=(1+u)/2
hu=lambda u:float(h((1+u)/2)); h0=hu(0.0)
R['hu']={str(u):hu(u) for u in [0,0.1,0.25,0.5,0.75,0.9,0.99,1.0]}
R['hu_slope_u0']=float((hu(1e-5)-hu(-1e-5))/2e-5)
R['hs_half']=float(hs(0.5)); R['hs_max']=float(max(hs(np.linspace(0.01,0.99,981))))
R['hs_at_u']={str(u):float(hs((1+u)/2)) for u in [0,0.5,0.9,1.0]}
# (b) sums. units RH=1, u=1/r. excess over far value h0
def excess_line(Rc): return quad(lambda r:hu(1/r)-h0,1,Rc,limit=400)[0]
def excess_shell(Rc): return quad(lambda r:(hu(1/r)-h0)*4*np.pi*r*r,1,Rc,limit=400)[0]
def excess_shell_ruler(Rc): return quad(lambda r:(hu(1/r)-h0)*4*np.pi*r*r*(1+1/r)**6,1,Rc,limit=400)[0]
def raw_shell(Rc): return quad(lambda r:hu(1/r)*4*np.pi*r*r,1,Rc,limit=400)[0]
Rs=[2,4,10,100,1000]
R['line_excess']={str(c):excess_line(c) for c in Rs}
R['shell_excess']={str(c):excess_shell(c) for c in Rs}
R['shell_excess_ruler']={str(c):excess_shell_ruler(c) for c in Rs}
R['shell_raw_over_h0_vol']={str(c):raw_shell(c)/(h0*4*np.pi*c**3/3) for c in Rs}
# heat deficit relative to far value inside horizon-to-R: compare with h0 * volume (4pi/3)(R^3-1)
# scaling in RH: heat excess = RH^3 * F(R/RH)  (by r=RH*s): record F at fixed R/RH; M=2RH so ~ M^3 not M^2
# Heat per own-clock tick with the clock: coordinate tick heat = sum N*h? (own tick = N coordinate tick) 
Nf=lambda u:(1-u)/(1+u)
R['shell_N_weighted_h']={str(c):quad(lambda r:hu(1/r)*Nf(1/r)*4*np.pi*r*r*(1+1/r)**6/(1) ,1,c,limit=400)[0] for c in [2,10,100]}
# falling body, proper time. M=2 (RH=1); areal radius Rr(r)=r(1+1/r)^2; start at rest at areal R0
M=2.0
def fall(R0):
    # heat per gate = int h(u(r)) dtau ; dtau = dRr/sqrt(2M/Rr-2M/R0); use areal radius as variable
    # u from areal radius: Rr=r(1+1/r)^2 -> r solves; u=1/r
    def u_of(Rr):
        # r^2+2r+1/r... solve r(1+1/r)^2=Rr -> (r+1)^2=Rr r -> r^2+(2-Rr) r+1=0 ; larger root
        b=Rr-2; return 1.0/((b+np.sqrt(b*b-4))/2)
    Rh=2*M  # = 4 RH
    f=lambda Rr: hu(min(u_of(Rr),1.0))/np.sqrt(2*M/Rr-2*M/R0)
    f0=lambda Rr: h0/np.sqrt(2*M/Rr-2*M/R0)
    Q=quad(f,Rh,R0,limit=400)[0]; tau=quad(lambda Rr:1/np.sqrt(2*M/Rr-2*M/R0),Rh,R0,limit=400)[0]
    Qf=quad(f0,Rh,R0,limit=400)[0]
    return Q,tau,Qf
fl={}
for R0f in [1.5,2,3,5,10,50]:
    R0=R0f*4  # areal radius in units of horizon areal radius 4 RH=2M
    Q,tau,Qf=fall(R0)
    E=np.sqrt(1-2*M/R0)  # energy per unit rest mass
    # mass m=n*h0 per tick (put in); per gate: m=h0. delivered energy m*E in units "bits a tick"
    fl[str(R0f)]=dict(Q_bits_per_gate=Q,tau_places=tau,Q_over_M=Q/M,Q_over_tau_h0=Q/(h0*tau),Q_over_8piM_m=Q/(8*np.pi*M*h0),Q_over_8piM_mE=Q/(8*np.pi*M*h0*E),Q_over_Qfar=Q/Qf)
R['fall']=fl
# (d) Landauer: T_inf=1/(8 pi M) (M=2RH). own-tick heat energy per gate at u: h*T_loc*ln2, T_loc=T_inf/N
Tinf=1/(8*np.pi*M)
R['landauer_own_tick_energy_over_Tinf_ln2']={str(u):hu(u)/Nf(u) for u in [0,0.5,0.9,0.99,0.999,0.999999]}
R['landauer_per_coord_tick_over_Tinf_ln2']={str(u):hu(u) for u in [0,0.5,0.9,0.99]}
# energy at infinity per fall: heat * T_inf ln2 per bit (red-shifted energy = T_loc*N). compare to mass m E
for R0f in [2,10,50]:
    Q=fl[str(R0f)]['Q_bits_per_gate']; R0=R0f*4
    R.setdefault('landauer_fall',{})[str(R0f)]=dict(E_heat_inf_over_m=Q*Tinf*np.log(2)/h0, ratio_to_E=Q*Tinf*np.log(2)/(h0*np.sqrt(1-2*M/R0)))
json.dump(R,open('results.json','w'),indent=1)
print(json.dumps(R,indent=1))
