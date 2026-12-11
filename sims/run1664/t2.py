import json, numpy as np
OUT={}
nu=np.array([1e-3,0.1,0.2,0.3,0.5,0.8])
OUT['a_over_aN_nu_cot_nu']=dict(zip(map(str,nu),(nu/np.tan(nu)).tolist()))
OUT['one_minus_nu2_over_3']=dict(zip(map(str,nu),(1-nu**2/3).tolist()))
# Eotvos for two bodies nu1, nu2: eta = 2(a1-a2)/(a1+a2)
def eta(n1,n2):
    a1=n1/np.tan(n1); a2=n2/np.tan(n2); return 2*(a1-a2)/(a1+a2)
OUT['eta_examples']={f'{n1},{n2}':float(eta(n1,n2)) for n1,n2 in [(0.3,0.1),(0.2,0.1),(0.11,0.1),(0.1,0.099)]}
OUT['eta_small_nu_formula']='eta = -(nu1^2 - nu2^2)/3 = -(2/3) nu^2 (d nu/nu) for nu1 = nu(1+d), nu2 = nu'
# constants
mp_GeV=0.938272; hbar_GeV_s=6.58212e-25; c=2.99792458e8; lP=1.616e-35; tP=5.391e-44
dm=(8.72-7.92)/931.494     # Ti-48 vs Pt-195 binding per nucleon difference over nucleon mass (AME-type values from memory, marked)
OUT['dm_over_m_TiPt']=dm
for bound,lab in [(1e-15,'central value 1e-15 as quoted'),(1.3e-14,'one-sigma total 1.3e-14 (9 stat + 9 syst in quadrature)'),(2.6e-14,'two sigma')]:
    nu_max=np.sqrt(3*bound/(2*dm))
    tau=nu_max*hbar_GeV_s/mp_GeV                # tick (s) if nu_p = m_p c^2 tau / hbar
    cube=2*(c/2)*tau*1.0*2/ (1.0)               # cube side = c_light tau / (1/2) = 2 c tau
    OUT[f'bound_{lab}']=dict(nu_proton_max=float(nu_max), tick_max_s=float(tau), tick_over_tP=float(tau/tP), cube_side_max_m=float(2*c*tau), cube_over_lP=float(2*c*tau/lP))
nuP=mp_GeV*(tP/hbar_GeV_s)
OUT['nu_proton_if_tick_is_Planck_time']=float(nuP)
OUT['eta_if_Planck']=float((2/3)*nuP**2*dm)
print(json.dumps(OUT,indent=1))
json.dump(OUT,open('<local-path>','w'),indent=1)
