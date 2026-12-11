import sys, json, numpy as np
sys.path.insert(0,'<local-path>')
OUT={}
def theta(k): return 0.5*np.arccos(np.prod(np.cos(k)))
def omega_s(k): return np.arccos(np.prod(np.cos(np.asarray(k)/2)))
def grad(f,k,h=1e-6):
    g=np.zeros(3)
    for a in range(3):
        e=np.zeros(3); e[a]=h; g[a]=(f(k+e)-f(k-e))/(2*h)
    return g
rng=np.random.default_rng(0)
rows=[]
for n in [(1,0,0),(1,1,0),(1,1,1),(1,2,3),(3,-1,2)]:
    n=np.array(n,float); n/=np.linalg.norm(n); q=sum(n[a]**2*n[b]**2 for a in range(3) for b in range(a+1,3))
    r=dict(n=n.tolist(),q=q)
    for eps in (0.05,0.1,0.2):
        k=eps*n
        r[f'(theta^2-k^2/4)/eps^4 [pred -q/12={-q/12:.6f}] eps={eps}']=(theta(k)**2-eps**2/4)/eps**4
        r[f'(w_s^2-k^2/4)/eps^4 [pred -q/48={-q/48:.6f}] eps={eps}']=(omega_s(k)**2-eps**2/4)/eps**4
        v=np.linalg.norm(grad(theta,k))*2
        r[f'1-|v|/c over eps^2 (theta) [pred q/2={q/2:.5f}] eps={eps}']=(1-v)/eps**2
        v2=np.linalg.norm(grad(omega_s,k))*2
        r[f'1-|v|/c over eps^2 (w_s) [pred q/8={q/8:.5f}] eps={eps}']=(1-v2)/eps**2
    rows.append(r)
    print(r)
OUT['expansion']=rows
# linear term: odd part of the dispersion
k=np.array([.3,.2,.1]); OUT['odd_part_theta']=float(abs(theta(k)-theta(-k))); OUT['odd_part_omega']=float(abs(omega_s(k)-omega_s(-k)))
# helicity: spectra of V_L and V_R at random k (run 1659 lib); V_R built with right turns
import importlib.util
sp=importlib.util.spec_from_file_location('l59','<local-path>'); l59=importlib.util.module_from_spec(sp); sp.loader.exec_module(l59)
dev=0; devm=0; devsym=0
for _ in range(40):
    k=rng.uniform(-3,3,3)
    pl=np.sort(l59.phs(l59.VL(k))); pr=np.sort(l59.phs(l59.VR(k)))
    dev=max(dev,np.abs(pl-pr).max())
    plm=np.sort(l59.phs(l59.VL(-k))); devm=max(devm,np.abs(pl-plm).max())
    devsym=max(devsym,l59.cmpset(pl,-pl))
OUT['spectrum_L_vs_R_maxdev']=float(dev); OUT['spectrum_k_vs_minus_k_maxdev']=float(devm); OUT['phase_sign_symmetry_maxdev']=float(devsym)
print('spectra V_L vs V_R',dev,' k vs -k',devm,' phi vs -phi',devsym)
# physical consequences (constants as written in the note: marked)
hbarc_GeV_m=1.97327e-16
lP=1.616e-35
res={}
Cmax=1/6; Cmean=1/5/2; Cw=1/24
for E_QG,lab in [(1e10,'quadratic bound scale 1e10 GeV (note: MEMORY, unverified)')]:
    for C,cl in [(Cmax,'theta band, (111): C = 1/6'),(Cmean,'theta band, sphere mean C = 1/10'),(Cw,'omega_s band, (111): C = 1/24')]:
        a=hbarc_GeV_m/(E_QG*np.sqrt(C)); res[lab+' | '+cl]=dict(a_max_m=a,a_over_lP=a/lP)
OUT['gamma_ray_quadratic_lattice_step']=res
# cavity: Delta c/c = (C(n) (p a)^2) with p a = E a/(hbar c); E = 1.2 eV; bound 1e-17 (note: VERIFIED snippet)
E_eV=1.2; hbarc_eV_m=1.97327e-7
a_cav=np.sqrt(1e-17/Cmax)*hbarc_eV_m/E_eV
OUT['cavity']=dict(a_max_m=a_cav, formula='Delta c/c = C (E a/hbar c)^2, C(111)=1/6 for the theta band, bound 1e-17')
# Planck-step values
a=lP; Ep=31.0
OUT['at_Planck_step']=dict(dv_over_c_31GeV_C16=Cmax*(Ep*a/hbarc_GeV_m)**2, cavity_dc_over_c=Cmax*(E_eV*a/hbarc_eV_m)**2)
print(json.dumps({k:v for k,v in OUT.items() if k!='expansion'},indent=1))
json.dump(OUT,open('<local-path>','w'),indent=1)
