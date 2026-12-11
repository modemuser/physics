"""Run 1672 T4: local speed of light and local Lorentz invariance under the two rules. sympy + 1D walk at three radii."""
import numpy as np, sympy as sp, json
OUT={}
U,k,m,p=sp.symbols('U k m p',positive=True)
N=(2-U)/(2+U); psi=1+U/2; L=psi**2
# massless: node law E = k/D, D = L/N per node link; places crossed per global tick = L * dE/dk ; local tick = N global ticks
D=L/N
speed_places_per_global=sp.simplify(L*sp.diff(k/D,k)); speed_local=sp.simplify(speed_places_per_global/N)
OUT['sympy_massless_places_per_local_tick']=str(speed_local)
# massive continuum law E = N sqrt(m^2 + k^2/psi^4): local energy E/N, local momentum per place p = k/psi^2 ... (k per node link; L = psi^2 places per link => p = k/L)
El=sp.sqrt(m**2+k**2/psi**4)
OUT['sympy_mass_shell_residual']=str(sp.simplify(El**2-(m**2+(k/L)**2)))
# the lattice law (node-event version): E_loc = arccos(cos(m L) cos(k))/L, p = k/L : E_loc^2 - m^2 - p^2 expanded in p L
OUT['lattice_residual_series_in_L']='by hand: cos E = cos(mL)cos(pL) => E_loc^2 = m^2 + p^2 - m^2 p^2 L^2/3 + O(L^4)  (no p^4 term in 1D; checked numerically below as rel_dev ~ L^2)'
# numeric: at three radii, fixed local p, m; relative deviation of E_loc from sqrt(m^2+p^2)
rows=[]
for Uv in [0.0,2/3,6/5]:
    Nv=(2-Uv)/(2+Uv); Lv=(1+Uv/2)**2
    for mv,pv in [(0.02,0.01),(0.0,0.02)]:
        E=np.arccos(np.cos(mv*Lv)*np.cos(pv*Lv))/Lv
        rows.append(dict(U=Uv,N=Nv,L=Lv,m=mv,p=pv,E_loc=E,E_cont=np.hypot(mv,pv),rel_dev=E/np.hypot(mv,pv)-1,pred_rel_dev=-(mv**2*pv**2*Lv**2/3)/(2*(mv**2+pv**2))))
OUT['lattice_numeric']=rows
# ---- 1D walk at three radii: uniform patch, massless packet, places per local tick
class W1:
    def __init__(s,n,D,theta):
        s.n=n;s.D=D;s.cc=np.cos(theta);s.ss=1j*np.sin(theta)
        s.R=np.zeros((D,n),complex); s.L=np.zeros((D,n),complex); s.t=0
    def step(s):
        # slot index = ticks until arrival; ring buffer with head s.t
        R=s.R;Lq=s.L;h=s.t%s.D
        a=R[h].copy(); b=Lq[h].copy(); R[h]=0; Lq[h]=0
        ra=s.cc*a+s.ss*b; la=s.ss*a+s.cc*b
        # send: right-mover from i to i+1 arrives after D ticks: slot (t+D)%D = h
        R[h,1:]+=ra[:-1]; Lq[h,:-1]+=la[1:]
        s.t+=1
    def prob(s): return (np.abs(s.R)**2+np.abs(s.L)**2).sum(0)
walk=[]
for Uv,SC in [(0.0,9),(2/3,9),(6/5,25)]:
    Nv=(2-Uv)/(2+Uv); psi=1+Uv/2; Lp=SC*psi**2; Dv=int(round(Lp/Nv))
    assert abs(Lp-round(Lp))<1e-9 and abs(Lp/Nv-Dv)<1e-9,(Lp,Dv)
    n=400; w=W1(n,Dv,0.0)
    ii=np.arange(n); x0=60.0; sg=15.0; k0=0.3
    # right-moving Bloch state of massless walk: R-only packet, eps = k0/D; lowest branch phases e^{-i eps s}
    for s_ in range(Dv):
        # amplitude arriving in s_ ticks
        w.R[s_]=np.exp(-((ii-x0)**2)/(4*sg**2))*np.exp(1j*k0*ii)*np.exp(-1j*(k0/Dv)*s_)
    # in the ring buffer index h=(t%D): slot index s_ corresponds to arrival at t=s_
    c0=(w.prob()*ii).sum()/w.prob().sum(); ts=[]
    T1_=40*Dv; 
    for t in range(T1_): w.step()
    c1=(w.prob()*ii).sum()/w.prob().sum()
    v=(c1-c0)/T1_       # nodes per global tick
    places_per_global=v*Lp; local=places_per_global/Nv
    walk.append(dict(U=Uv,N=Nv,places_per_node_link=Lp,D=Dv,v_nodes_per_tick=v,places_per_local_tick=local,places_per_local_tick_flat=1.0))
    print(walk[-1],flush=True)
OUT['walk_massless']=walk
json.dump(OUT,open('<local-path>','w'),indent=1,default=float)
print(json.dumps({k_:OUT[k_] for k_ in ['sympy_massless_places_per_local_tick','sympy_mass_shell_residual','lattice_residual_series_in_L']},indent=1))
for r in rows: print(r)
