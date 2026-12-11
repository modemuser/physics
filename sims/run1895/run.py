import sys, json
sys.dont_write_bytecode = True
import sympy as sp, mpmath as mp
mp.mp.dps = 30
R = {}
def P(*a):
    print(*a)
M, rho, u, th, ph = sp.symbols('M rho u theta phi', positive=True)
# ---------- 1. inversion
U = M/(2*rho)
al, om = (1-U)/2, (1+U)/2
N, psi = al/om, 2*om
rp = M**2/(4*rho)
Up = U.subs(rho, rp)
chk = {}
chk['u_prime=1/u'] = sp.simplify(Up - 1/U)
Np = ((1-Up)/(1+Up)); chk['N_prime=-N'] = sp.simplify(Np + N)
psip = 1+Up; chk['psi_prime=psi/u'] = sp.simplify(psip - psi/U)
alp, omp = (1-Up)/2, (1+Up)/2
chk['alpha_prime=-alpha/u'] = sp.simplify(alp + al/U)
chk['omega_prime=omega/u'] = sp.simplify(omp - om/U)
chk['alpha_prime+omega_prime=1'] = sp.simplify(alp+omp-1)
# spatial form: psi'^4 (drho'^2 + rho'^2 dOmega^2) vs psi^4(...): drho'/drho
J = sp.diff(rp, rho)
chk['radial: psi_p^2 |drho_p| - psi^2 drho'] = sp.simplify(psip**2*(-J) - psi**2)
chk['angular: psi_p^4 rho_p^2 - psi^4 rho^2'] = sp.simplify(psip**4*rp**2 - psi**4*rho**2)
chk['Jacobian^2 vs u^4: (drho_p/drho)^2 - u^4'] = sp.simplify(J**2 - U**4)
P("1. inversion exact residues (all should be 0):")
for k,v in chk.items(): P("  ",k,'=',v)
R['inversion_residues'] = {k:str(v) for k,v in chk.items()}
# reading tests at sample u
P("   readings at sample u (outside point u<1, its mirror u'=1/u):")
rows=[]
for uu in [0.1,0.5,0.9,0.99]:
    a,o = (1-uu)/2,(1+uu)/2; a2,o2 = -a/uu, o/uu
    # (i) swap roles & reverse tick: alpha_own=omega', omega_own=alpha'
    i_ok = (o2>=0 and a2>=0 and abs(o2+a2-1)<1e-12 and o2<=1)
    # (i') swap with sign: alpha_own=-alpha', omega_own=omega'
    i2 = (-a2, o2)
    # (ii) same counts, time reversed: (alpha,omega) own at mirror point
    rows.append(dict(u=uu, alpha_p=a2, omega_p=o2, sum=a2+o2, i_swap=(o2,a2), i_swap_admissible=i_ok,
        i_abs=(-a2,o2), i_abs_sum=-a2+o2, ii_own=(a,o), ii_sum=a+o,
        ruler_formula_psi_p=1+1/uu, ruler_2omega_p=2*o2, ruler_ii=2*o, ratio_ii_to_geom=(2*o)/(1+1/uu)))
    P("   u=%.2f alpha'=%.4f omega'=%.4f | (i) swap=(%.4f,%.4f) admissible=%s | |alpha'|+omega'=%.4f | (ii) own=(%.4f,%.4f) | ruler 2w'=%.4f psi'=%.4f ruler_ii=%.4f (ratio to psi' = u = %.4f)"%(uu,a2,o2,o2,a2,i_ok,-a2+o2,a,o,2*o2,1+1/uu,2*o,(2*o)/(1+1/uu)))
R['readings']=rows
# ---------- 2. circle
s = sp.sin(th)
rho_th = M/(2*sp.sin(th))
Nth = (1-s)/(1+s)
P("2. N(theta)-tan^2(pi/4-theta/2) =", sp.simplify(Nth - sp.tan(sp.pi/4-th/2)**2))
s_th = (M/2)*(1/s - s) - M*sp.log(s)   # proper distance from limit
P("   s(theta) = (M/2)(1/sin-sin) - M ln sin ; check ds/dtheta = psi^2 drho/dtheta :",
  sp.simplify(sp.diff(s_th, th) - (1+s)**2*sp.diff(rho_th, th)))
# light time in phi: u=tanh phi, N=e^{-2phi}
uf = sp.tanh(ph)
rho_f = M/(2*uf)
psi_f = 1+uf; N_f = (1-uf)/(1+uf)
dtdph = sp.simplify(-(psi_f**2/N_f)*sp.diff(rho_f, ph))   # |dt/dphi| along radial light ray
P("   N - exp(-2phi) =", sp.simplify(N_f - sp.exp(-2*ph)))
P("   dt/dphi - 8M/(1-e^{-4phi})^2 =", sp.simplify(sp.simplify(dtdph.rewrite(sp.exp)) - 8*M/(1-sp.exp(-4*ph))**2))
t_f = 8*M*ph + 2*M*sp.log(1-sp.exp(-4*ph)) - 2*M/(1-sp.exp(-4*ph))
P("   d/dphi[8M phi + 2M ln(1-e^{-4phi}) - 2M/(1-e^{-4phi})] - 8M/(1-e^{-4phi})^2 =",
  sp.simplify(sp.diff(t_f, ph) - 8*M/(1-sp.exp(-4*ph))**2))
# numeric check of t(phi) vs quad
Mv=mp.mpf(1)
f=lambda x: 8*Mv/(1-mp.e**(-4*x))**2
num = mp.quad(f,[0.5,2.0]); ana = (8*Mv*2.0+2*Mv*mp.log(1-mp.e**-8)-2*Mv/(1-mp.e**-8))-(8*Mv*0.5+2*Mv*mp.log(1-mp.e**-2)-2*Mv/(1-mp.e**-2))
P("   t(phi) numeric vs closed form (diff):", mp.nstr(num-ana,5))
# periodicity: correction terms depend on e^{-4phi}: invariant under phi->phi+i pi/2
shift_half = sp.simplify(sp.exp(-4*(ph+sp.I*sp.pi/2)) - sp.exp(-4*ph))
shift_full = sp.simplify(sp.exp(-2*(ph+sp.I*sp.pi)) - sp.exp(-2*ph))
P("   e^{-4phi} under +i pi/2:", shift_half, "; N=e^{-2phi} under +i pi:", shift_full,
  "; N under +i pi/2: N' =", sp.simplify(sp.exp(-2*(ph+sp.I*sp.pi/2))/sp.exp(-2*ph)), "x N")
P("   => Delta t(+i pi/2) = 8M*i*pi/2 = 4 pi i M (= i beta/2),  Delta t(+i pi) = 8 pi i M = 2 pi i/kappa, kappa=1/(4M): exact")
P("   u under +i pi/2:", sp.simplify(sp.tanh(ph+sp.I*sp.pi/2) - sp.coth(ph)), "(u -> 1/u)")
# theta continuation on the real circle
P("   near limit: eps=pi/2-theta; 1-u =", sp.series(1-sp.sin(th), th, sp.pi/2, 4).removeO().subs(th, sp.pi/2-sp.Symbol('e')).expand() )
# real continuation past pi/2: u=sin theta, check that u(pi-theta)=u(theta) -> same rho, tau flips sign
P("   sin(pi-theta)-sin(theta) =", sp.simplify(sp.sin(sp.pi-th)-sp.sin(th)), "; cos(pi-theta)+cos(theta) =", sp.simplify(sp.cos(sp.pi-th)+sp.cos(th)))
# proper distance in terms of eps: s ~ ? ; N ~ kappa s => eps^2 ~ s
e=sp.symbols('e',positive=True)
ser = sp.series(s_th.subs(th, sp.pi/2-e).subs(M,1), e, 0, 6)
P("   s(pi/2-eps)/M series:", ser)
# sheets table
sheets=[("(0,pi/2)","outside, fall to the limit","u: 0->1, tau>0, N: 1->0"),
        ("(pi/2,pi)","real continuation: same rho, tau<0 (the radial path turns back out; double cover in sqrt(s))","u: 1->0"),
        ("(pi,3pi/2)","u<0: M->-M, rho=M/(2 sin) <0 read as |rho| with -M: N: 1->inf","alpha<->omega swapped at -u"),
        ("(3pi/2,2pi)","u<0 again, back out","")]
R['sheets']=sheets
# the inverted side (u>1) is imaginary theta: sin theta = coth phi, tau = +-i sqrt(u^2-1)
P("   inverted side u>1: sin(theta)=u>1 needs theta=pi/2+i*arccosh(u); tau^2=1-u^2<0; alpha'=-alpha/u<0 gives tau=2 sqrt(alpha' omega') imaginary:",
  sp.simplify((1-Up**2) - 4*alp*omp))
# u -> -u
P("   u->-u: alpha<->omega:", sp.simplify(((1+U)/2) - ((1-(-U))/2)), "N->1/N:", sp.simplify((1+U)/(1-U) - ((1-(-U))/(1+(-U)))))
# ---------- 3. counts
P("3. entropy tabulation, limit sphere u=1 (psi=2, psi^4=16)")
A_coord = sp.pi*M**2; A_prop = 16*A_coord
tab=[]
ell_over_a = sp.sqrt(3)/2
def row(name, c):
    a_eq = 2*sp.sqrt(c)   # S = c A/a^2 = A/4 (G=hbar=k=1) -> a^2 = 4c
    return (name, sp.nsimplify(c), float(c), float(a_eq))
# one-place-thick shell P = 4 sqrt3/a^2 * A_coord * (thickness/ell) ; = (sqrt3/4)(A_prop/a^2) at thickness ell
for name,c in [("1 place thick (ds=ell), one side", sp.sqrt(3)/4),
               ("same, both sides of the shell (x2)", sp.sqrt(3)/2),
               ("crossing links, one place each", sp.sqrt(3)/8),
               ("crossing links x psi^2=4", sp.sqrt(3)/2),
               ("shell one cube side thick (ds=a, B=4M), one side", sp.Rational(1,2)),
               ("same, both sides", sp.Integer(1)),
               ("1 place thick x ln2 (a bit a place)", sp.sqrt(3)/4*sp.log(2)),
               ("both sides x ln2", sp.sqrt(3)/2*sp.log(2)),
               ("both sides, ds=a, x ln2", sp.log(2))]:
    r=row(name,c); tab.append(r); P("   %-48s c=%-12s = %.6f   a_eq=2 sqrt(c)=%.4f l_P"%(r[0],r[1],r[2],r[3]))
P("   needed c for a=2.287:", 2.287**2/4, " for a=1.1435:", 1.1435**2/4, " for a=1:", 0.25, " for a=2/sqrt3:", (2/3**.5)**2/4)
R['entropy_table']=tab
# B5: angle over 8 pi M ticks at rho_1: Delta = 8 pi M/B ; s(rho_1) ~ 4M/B  =>  Delta = 2 pi s1 (units of a)
Bs,Ms=sp.symbols('B M',positive=True)
rho1=(Ms/2)*Bs/(Bs-2)
s1=sp.simplify((rho1 - Ms**2/(4*rho1) + Ms*sp.log(2*rho1/Ms)))
lim=sp.limit(s1*Bs/Ms, Bs, sp.oo)
P("   s(rho_1)*B/M -> ", lim, " (so s1 ~ 4M/B)")
P("   angle over 8 pi M ticks at rho_1 : (B-1)/B^2*8 pi M ~ 8 pi M/B = 2 pi s1 /unit:", sp.simplify(8*sp.pi*Ms/Bs - 2*sp.pi*(4*Ms/Bs)))
# at B=4M/a: s1=a ; theta_1 : eps ~ 2/sqrt(B)
P("   per-tick angle at rho_1 ~ 1/B equals kappa=1/(4M) iff B=4M (angle per tick = Rindler rapidity per tick)")
P("   rho_1 in phi: phi1 = atanh(1-2/B) = 1/2 ln(B-1):", sp.simplify(sp.atanh(1-2/Bs) - sp.log(Bs-1)/2))
# (c) wrapping a flat count round a circle
P("   wrapping: L/R with L=circumference, R=radius (limit sphere: coordinate radius M/2, areal 2M, psi=2):")
wr=[("flat L=pi M , flat R=M/2",sp.pi*Ms/(Ms/2)),("proper L=4 pi M, areal R=2M",4*sp.pi*Ms/(2*Ms)),
    ("flat L=pi M , areal R=2M",sp.pi*Ms/(2*Ms)),("proper L=4 pi M, flat R=M/2",4*sp.pi*Ms/(Ms/2))]
for n,v in wr: P("     %-32s angle = %s = %.5f"%(n,v,float(v)))
R['wrap']=[(n,str(v),float(v)) for n,v in wr]
P("   BOT-245 quarter turn = pi/2 ; 2 pi/psi^2(limit)=2pi/4 =", float(2*sp.pi/4))
# far time in e-folds
P("4. near the limit: delta=rho-M/2; inversion delta' = -u delta :", sp.simplify((rp-M/2) + U*(rho-M/2)))
P("   t = -4M ln delta + ... ; time per e-fold of delta = 4M = 1/kappa; per e-fold of s ... same")
for k,v in chk.items(): assert v==0, k
json.dump(R, open('results.json','w'), indent=1, default=str)
