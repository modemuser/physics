"""Run 1797: local-rate rule for two finite bodies at rest. sympy exact."""
import json, sympy as sp
a1,a2,d,s,eps = sp.symbols('a1 a2 d s epsilon', positive=True)
b1,b2 = sp.symbols('b1 b2')
out = {}
lam = sp.symbols('lam', positive=True)   # 1/d

# ---- 1. local-rate closure: b1 = a1 (1 - b2/(2d))/(1 + a2/(2d)), b2 likewise
sol = sp.solve([sp.Eq(b1*(1+a2/(2*d)), a1*(1-b2/(2*d))), sp.Eq(b2*(1+a1/(2*d)), a2*(1-b1/(2*d)))], [b1,b2], dict=True)[0]
B1 = sp.factor(sol[b1]); B2 = sp.factor(sol[b2])
out['b1'] = str(B1); out['b2'] = str(B2)
ser = lambda e, n=4: sp.series(sp.simplify(e.subs(d, 1/lam)), lam, 0, n).removeO()
out['b1_series'] = str(sp.expand(ser(B1))); out['b2_series'] = str(sp.expand(ser(B2)))
# test limit a1 -> 0 : b2 -> a2 ; b1/a1 -> N of body 2 alone with U = a2/(2d)
U = a2/(2*d)
out['test_limit_b1_over_a1_minus_run1796'] = str(sp.simplify(sp.limit(B1/a1, a1, 0) - a2*0 - (1-U)/(1+U)))  # b2->a2, so N_1=(1-a2/2d)/(1+a2/2d)
out['test_limit_b2'] = str(sp.limit(B2, a1, 0))

# ---- 2. masses and interaction coefficient
Mruler = a1+a2
Mg00 = (a1+a2+B1+B2)/2
out['M_g00_series'] = str(sp.expand(ser(Mg00,4)))
out['M_g00_minus_M_ruler_series'] = str(sp.expand(ser(Mg00-Mruler,4)))
# BL (from memory): m_i = a_i (1 + a_j/(2d)), M = a1+a2.  Verify algebra: near puncture 1, psi = a1/(2 r1) + (1 + a2/2d) + ...
# = (a1/2r1)(1 + 2 r1 (1+a2/2d)/a1): conformal inversion gives other-end mass a1 (1 + a2/2d)^... checked below as series
m1BL = a1*(1+a2/(2*d)); m2BL = a2*(1+a1/(2*d))
def coeffs(Mtot, m1, m2):
    E = sp.expand(ser(Mtot - m1 - m2, 4))
    return E, sp.simplify(-E.coeff(lam,1)/(a1*a2)), sp.simplify(E.coeff(lam,2)/(a1*a2*(a1+a2))), sp.factor(E.coeff(lam,3))
res = {}
# BL itself
res['BL_ruler_total_C2'] = coeffs(Mruler, m1BL, m2BL)
# local-rate: own masses
N1 = (1 - B2/(2*d))/(1 + a2/(2*d)); N2 = (1 - B1/(2*d))/(1 + a1/(2*d))
res['C2_ruler_monopole_total_ruler'] = coeffs(Mruler, a1*(1+a2/(2*d)), a2*(1+a1/(2*d)))
# C3: clock-redshift mass m_i = (clock amount b_i)/N_i... = a_i; clock mass at the body's place: m_i^C3 = a_i (1+u_i)/(1-u_i) in CRY notes (superposed). Here:
res['own_mass_clock_over_N_equals_a'] = str(sp.simplify(B1/N1 - a1))
# g00 total with C2 own masses
res['C2_own_masses_total_g00'] = coeffs(Mg00, a1*(1+a2/(2*d)), a2*(1+a1/(2*d)))
# own mass fixed by local clock: M_i^clock = b_i (1+u)/(1-u)?? use E_Killing of test body: m1 N(u2) -> already C2 to all orders for test
# C8 (marking net): a_i = m_i(1 - a_j/2d) -> m_i = a_i/(1 - a_j/2d)
res['C8_ruler_total'] = coeffs(Mruler, a1/(1-a2/(2*d)), a2/(1-a1/(2*d)))
res['C8_g00_total'] = coeffs(Mg00, a1/(1-a2/(2*d)), a2/(1-a1/(2*d)))
# C8 analogue with clock amounts: b_i = m_i (1 - b_j/2d)?  (marking at the clock count)
res['C8_clock_amounts_g00_total'] = coeffs(Mg00, B1/(1-B2/(2*d)), B2/(1-B1/(2*d)))
out['interaction'] = {k:(v if isinstance(v,str) else [str(x) for x in v]) for k,v in res.items()}

# ---- 4. alternative closures
b1s = a1*(1-a2/(2*d))/(1+a2/(2*d)); b2s = a2*(1-a1/(2*d))/(1+a1/(2*d))   # (i) superposed lapse of the other body
out['closure_i_b1'] = str(sp.simplify(b1s))
out['closure_i_minus_exact_b1_series'] = str(sp.expand(ser(b1s-B1,5)))
c = sp.symbols('c')
b1c = a1*(1-c/d); b2c = a2*(1-c/d)
out['closure_ii_c_from_Mg00_eq_Mruler'] = str(sp.solve(sp.Eq(b1c+b2c, a1+a2), c))
# ii-bis: match total-mass equality only at the level of the exact b: what c reproduces exact b's sum at O(1/d)?
out['exact_b_sum_minus_(a1+a2)_O(1/d)'] = str(sp.simplify(ser(B1+B2-a1-a2,2)))

# ---- 3. Einstein tensor of g = diag(-N^2, psi^4 delta), static, by the standard reduction (checked below against the Lean formula):
# R3_ij = -(phi_ij - phi_i phi_j) - (lap phi + |grad phi|^2) delta_ij  (n = 3, h = e^{2 phi} delta, phi = 2 ln psi)
# D_i D_j N = N_ij - Gamma^k_ij N_k, Gamma^k_ij = d_ik phi_j + d_jk phi_i - d_ij phi_k
# G_00 = N^2 R3/2 ; G_ij = R3_ij - D_iD_jN/N - (h_ij/2)(R3 - 2 lap_h N/N) ; G_0i = 0 (static, by hand)
x,y,z = sp.symbols('x y z', real=True); XS=[x,y,z]
r1 = sp.sqrt(x**2+y**2+(z-d/2)**2); r2 = sp.sqrt(x**2+y**2+(z+d/2)**2)
def Gtensor(b1v,b2v):
    psi = 1 + a1/(2*r1) + a2/(2*r2); chi = 1 - b1v/(2*r1) - b2v/(2*r2)
    N = chi/psi; phi = 2*sp.log(psi)
    ph = [sp.diff(phi,v) for v in XS]; phij = [[sp.diff(phi,u,v) for v in XS] for u in XS]
    lap = sum(phij[i][i] for i in range(3)); g2 = sum(q**2 for q in ph)
    R3ij = [[-(phij[i][j]-ph[i]*ph[j]) - (lap+g2)*(1 if i==j else 0) for j in range(3)] for i in range(3)]
    R3 = sum(R3ij[i][i] for i in range(3))*psi**-4
    Ni = [sp.diff(N,v) for v in XS]; Nij = [[sp.diff(N,u,v) for v in XS] for u in XS]
    def Gam(k,i,j): return (1 if i==k else 0)*ph[j]+(1 if j==k else 0)*ph[i]-(1 if i==j else 0)*ph[k]
    DDN = [[Nij[i][j]-sum(Gam(k,i,j)*Ni[k] for k in range(3)) for j in range(3)] for i in range(3)]
    lapN = sum(DDN[i][i] for i in range(3))*psi**-4
    h = psi**4
    G = [[R3ij[i][j]-DDN[i][j]/N-(h*(1 if i==j else 0)/2)*(R3-2*lapN/N) for j in range(3)] for i in range(3)]
    G00 = N**2*R3/2
    return G, G00, psi, chi, N
mid={x:0,y:0,z:0}
Gs,G00s,_,_,_ = Gtensor(a1,a2)
Gl,G00l,psiL,chiL,NL = Gtensor(B1,B2)
tid = lambda e: sp.factor(sp.simplify(e.subs(mid)))
out['G00_super_midpoint']=str(tid(G00s)); out['G00_local_midpoint']=str(tid(G00l))
gp={x:sp.Rational(1,3),y:sp.Rational(1,5),z:sp.Rational(1,7)}
out['G00_local_generic_point_a1=1_a2=2_d=5']=str(sp.simplify(G00l.subs(gp).subs({a1:1,a2:2,d:5})))
out['G_super_zz_cov_midpoint']=str(tid(Gs[2][2])); out['G_super_xx_cov_midpoint']=str(tid(Gs[0][0]))
out['G_local_zz_cov_midpoint']=str(tid(Gl[2][2])); out['G_local_xx_cov_midpoint']=str(tid(Gl[0][0]))
out['G_offdiag_midpoint']=[str(tid(Gl[0][1])),str(tid(Gl[0][2])),str(tid(Gl[1][2]))]
lean = 64*a1*a2/(d**2*(d**2-(a1+a2)**2))
out['super_Gzz_cov_over_lean_formula'] = str(sp.simplify(tid(Gs[2][2])/lean))
out['super_Gxx_over_Gzz_expected_-1/2'] = str(sp.simplify(tid(Gs[0][0])/tid(Gs[2][2])))
for nm,G in (('super',Gs),('local',Gl)):
    for idx,nn in ((2,'zz'),(0,'xx')):
        e = sp.simplify(tid(G[idx][idx]).subs(d,1/lam))
        out['G%s_cov_midpoint_series_%s'%(nn,nm)] = str(sp.factor(sp.series(e, lam, 0, 8).removeO()))
print(json.dumps(out,indent=1)[-3500:],flush=True)
# flux over midplane z=0 by numerical quadrature (digits; the exact series was too slow): (1/8pi) int w G^z_z 2 pi rho drho
import mpmath as mp
mp.mp.dps = 15
rho = sp.symbols('rho', positive=True)
def make(G,psi,N,weight):
    pt={y:0,z:0}
    mixed = (G[2][2]/psi**4).subs(pt)
    w = {'N_psi6':N*psi**6,'bare':1}[weight].subs(pt)
    return sp.lambdify((x,a1,a2,d),(w*mixed)*x/4,'mpmath')
psiS=1 + a1/(2*r1) + a2/(2*r2); NS=(1 - a1/(2*r1) - a2/(2*r2))/psiS
fl={}
for nm,(G,psi,N) in {'local':(Gl,psiL,NL),'super':(Gs,psiS,NS)}.items():
    for w in ('N_psi6',):
        f = make(G,psi,N,w)
        for (A1,A2,D) in ((1,2,20),(1,2,40),(1,1,40)):
            val = mp.quad(lambda X: f(X,A1,A2,D),[0,D/2,D,4*D,mp.inf])
            fl['%s_%s_a1=%d_a2=%d_d=%d_over_Newton'%(nm,w,A1,A2,D)] = str(val/(mp.mpf(A1*A2)/D**2))
            print(nm,w,A1,A2,D,val/(mp.mpf(A1*A2)/D**2),flush=True)
out['midplane_flux_over_8pi_divided_by_a1a2_over_d2']=fl
json.dump(out, open(__file__.replace('run.py','results.json'),'w'), indent=1)
