import sympy as sp, json, mpmath as mp
mp.mp.dps=30
G0s=sp.Symbol('G0'); G0=mp.gamma(mp.mpf(1)/4)**4/(4*mp.pi**3)
pi=mp.pi
res={'G0':str(G0)}
kap=3*G0-2   # 3G0-2
def lP(G): return mp.sqrt(G)
def row(name,G):
    return {'name':name,'G_axis2':float(G),'lP_axis':float(mp.sqrt(G)),'step_in_lP':float(1/mp.sqrt(G)),'cube_in_lP':float(2/mp.sqrt(G)),
            'nats_per_cube_face_site(A=4 axis^2, S=A/4G)':float(1/G)}
rows=[]
rows.append(row('a1 rate m/T=2nu/pi : 48/pi^2',48/pi**2))
rows.append(row('a2 chance q=2nu/pi per arriving tick, small nu: 24/pi^2',24/pi**2))
rows.append(row('b rate m/T=nu/(2pi): 12/pi^2',12/pi**2))
rows.append(row('c rate m/T=nu: 24/pi',24/pi))
Gd=24/(pi**2*(3*G0-1))
rows.append(row('d horizon: M_max/(pi/2) = 24/(pi^2(3G0-1))',Gd))
# f: q = sin nu small nu: M = 6 q/pi cube = 12 nu/pi axis
rows.append(row('f q=sin nu, small nu: 12/pi',12/pi))
res['rows']=rows
# check M_max
Mmax_cube=6/(pi*(3*G0-1)); res['Mmax_cube']=float(Mmax_cube); res['Mmax_axis']=float(2*Mmax_cube)
res['d_check']=float(2*Mmax_cube/(pi/2))-float(Gd)
# M(nu) chance reading
def Maxis(q): return 12*q/(pi*(1+q*kap))
def Mchance(nu): return Maxis(2*nu/pi)
res['M_over_nu_chance']={}
for nu in [0.01,0.1,0.3,pi/8,pi/4,pi/3,1.2,pi/2]:
    nu=mp.mpf(nu); res['M_over_nu_chance'][float(nu)]=float(Mchance(nu)/nu)
res['ratio_G_max_to_small']=float(Gd/(24/pi**2)); res['one_over_3G0m1']=float(1/(3*G0-1))
res['small_nu_expansion']='M/nu = (24/pi^2)/(1+2 kap nu/pi), kap=3G0-2=%s'%float(kap)
# universality: M_axis(q)=G nu, q(pi/2)=1 -> G=Gd ; q(nu)=pi G nu/(12 - pi G kap nu)
def q_univ(nu,G=Gd): return pi*G*nu/(12-pi*G*kap*nu)
res['q_univ']={}
for n in [1,2,3,4,8,20,100]:
    nu=pi/2/n
    res['q_univ'][n]={'nu':float(nu),'q_univ':float(q_univ(nu)),'q_bounce_1_over_n':1.0/n,'q_sin_nu':float(mp.sin(nu)),'ratio_univ_over_bounce':float(q_univ(nu)*n)}
res['q_univ_small_nu_coeff']=float(pi*Gd/12); res['q_univ_small_over_2nu/pi']=float(pi*Gd/12/(2/pi))
res['q_univ_small_over_2nu/pi_exact']='1/(3G0-1)=%s'%float(1/(3*G0-1))
# check: pi*Gd/12 / (2/pi) = pi^2 Gd/24 = 1/(3G0-1)
res['check_q_ratio']=float(pi**2*Gd/24)-float(1/(3*G0-1))
# alpha_G at the heaviest body G nu^2
res['alphaG_heaviest']=float(Gd*(pi/2)**2); res['alphaG_heaviest_closed']=float(6/(3*G0-1))
# horizon entropy Bekenstein with areal radius 2M: S = 4 pi M^2 / G
Mm=2*Mmax_cube
res['S_nats_one_place_horizon_Gd']=float(4*pi*Mm**2/Gd)
res['S_check_4piG nu^2']=float(4*pi*Gd*(pi/2)**2)
# old numbers
g_old=8/(pi**2*G0); res['old_g']=float(g_old); res['old_cell_in_lP']=float(1/mp.sqrt(g_old)); res['old_cell_closed_pi_sqrt(G0/8)']=float(pi*mp.sqrt(G0/8))
res['old_M_max_cells']=float(4/(pi*G0)); res['old_nats_flat_square']=float(pi**2*G0/32)
res['old_over_new_Mmax']=float((4/(pi*G0))/Mmax_cube)
res['old_g_in_axis2_if_cell_is_cube']=float(g_old*4)
res['G0_half_nat_needed']=float(1.404)
# mass-dependent light speed note: c(nu)^2 = nu cot(nu)/4 cube-units ; relative size at nu=pi/8
res['nu_cot_nu_at_pi8']=float(mp.mpf(pi/8)*mp.cot(pi/8))
# Planck mass in nu: G nu^2 = 1
for k,G in [('a2',24/pi**2),('d',Gd)]:
    res['nu_Planck_'+k]=float(1/mp.sqrt(G))
json.dump(res,open('<local-path>','w'),indent=1)
print(json.dumps(res,indent=1))
