# Run 1948: 'the ratio stays put': what a laboratory can see of its own speed in the lepton masses;
# the shortfall below 2/9 as amplitude or as a radiative correction; the look-elsewhere list.
# Observer's side throughout. Measured values are GUIDES (masses: CRY-843's, the Particle Data
# Group listing of 2026; everything marked 'memory' is from memory).
import os, json
import sympy as sp
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 40
out = {}
def show(k, v):
    out[k] = v if isinstance(v, (str, list, dict)) else str(v)
    print(f"{k}: {out[k]}")

# ---------------------------------------------------------------- item 1: test theory, round trips
v, a, b, d, eps, L = sp.symbols('v a b d epsilon L', positive=True)
# preferred frame (T, X, Y), light at speed 1; laboratory: t = a T + eps x, x = b (X - v T), y = d Y
# a rod of laboratory length L along the motion has preferred-frame length L/b; across: L/d
T_out, T_back = (L/b)/(1 - v), (L/b)/(1 + v)
t_out = a*T_out + eps*L          # the far end is at x = L
t_back = a*T_back - eps*L        # back to x = 0
c_one_out = sp.simplify(L/t_out); c_one_back = sp.simplify(L/t_back)
c_two_par = sp.simplify(2*L/(t_out + t_back))
T_perp = 2*(L/d)/sp.sqrt(1 - v**2)
c_two_perp = sp.simplify(2*L/(a*T_perp))
show('1 one-way out (depends on eps)', c_one_out)
show('1 one-way back (depends on eps)', c_one_back)
show('1 two-way along', c_two_par)
show('1 two-way across', c_two_perp)
g = 1/sp.sqrt(1 - v**2)
show('1 SR values (a=1/gamma, b=gamma, d=1): along, across',
     [str(sp.simplify(c_two_par.subs({a: 1/g, b: g}))), str(sp.simplify(c_two_perp.subs({a: 1/g, d: 1})))])
show('1 eps in two-way', str(sp.diff(c_two_par, eps)))
# a rate f0 of a clock at rest in the laboratory, seen from the preferred frame: f0 * a ; ratio of two: a cancels
# a universal factor F(v) on all masses cancels in every ratio; the reading of CRY-709 is NOT universal:
dl = sp.symbols('delta', real=True)
A = sp.symbols('A', positive=True)
r2 = sp.sqrt(2)
x = [1 + r2*sp.cos(dl + 2*sp.pi*k/3) for k in range(3)]      # k=0 tau, k=1 electron, k=2 muon at delta = 2/9
sens = [sp.N((2*sp.diff(x[k], dl)/x[k]*dl).subs(dl, sp.Rational(2, 9)), 8) for k in range(3)]
show('1 d ln m / d ln delta at 2/9 (tau, e, mu)', [str(s) for s in sens])

# ---------------------------------------------------------------- item 3: what is independent of delta
e1 = sp.simplify(sum(x)); e2 = sp.simplify(sp.expand(x[0]*x[1] + x[1]*x[2] + x[2]*x[0]))
e3 = sp.simplify(sp.expand_trig(sp.expand(x[0]*x[1]*x[2])))
e3_claim = -sp.Rational(1, 2) + sp.cos(3*dl)/r2
show('3 e1 (sum of roots / A)', e1)
show('3 e2 (pair sum of roots / A^2)', sp.simplify(e2))
show('3 e3 - (-1/2 + cos(3 delta)/sqrt2)', sp.simplify(sp.expand_trig(e3 - e3_claim)))
show('3 sum of masses / A^2', sp.simplify(sum(sp.expand(xx**2) for xx in x)))
show('3 Q', sp.simplify(sum(sp.expand(xx**2) for xx in x)/e1**2))
show('3 numeric check e3', [str(sp.N((x[0]*x[1]*x[2] - e3_claim).subs(dl, t), 15)) for t in (0.1, 0.7, 2.0)])

# ---------------------------------------------------------------- measured guides (CRY-843)
me, mmu, mtau, dtau = mp.mpf('0.51099895069'), mp.mpf('105.6583755'), mp.mpf('1776.93'), mp.mpf('0.09')
rel_mue = mp.mpf('2.2e-8')                 # relative error of m_mu/m_e (CODATA; memory)
alpha = 1/mp.mpf('137.035999')             # memory
D29 = mp.mpf(2)/9
c = [mp.cos(D29 + 2*mp.pi*k/3) for k in range(3)]   # 0 tau, 1 e, 2 mu

def fit(m_e, m_mu, m_tau):
    """amplitude and phase from three masses (no assumption)."""
    s = [mp.sqrt(m_tau), mp.sqrt(m_e), mp.sqrt(m_mu)]
    mean = sum(s)/3
    z = sum((s[k]/mean)*mp.e**(-2j*mp.pi*k/3) for k in range(3))   # = (3a/2) e^{i delta}
    return abs(z)*2/3, mp.arg(z), (m_e + m_mu + m_tau)/(sum(s))**2

a_pole, d_pole, Q_pole = fit(me, mmu, mtau)
dQ_dtau = (fit(me, mmu, mtau + dtau)[2] - fit(me, mmu, mtau - dtau)[2])/2
show('0 pole masses: amplitude - sqrt2', mp.nstr(a_pole - mp.sqrt(2), 6))
show('0 pole masses: delta - 2/9', mp.nstr(d_pole - D29, 6))
show('0 pole masses: Q - 2/3 and its error from the tau', [mp.nstr(Q_pole - mp.mpf(2)/3, 6), mp.nstr(dQ_dtau, 6)])
# reproduce the shortfall with amplitude sqrt2 exactly
f = lambda t: ((1 + mp.sqrt(2)*mp.cos(t + 4*mp.pi/3))/(1 + mp.sqrt(2)*mp.cos(t + 2*mp.pi/3)))**2 - mmu/me
d_mu = mp.findroot(f, D29)
show('0 reproduced: delta from mu/e at amplitude sqrt2', mp.nstr(d_mu, 12))
show('0 reproduced: relative shortfall', mp.nstr((D29 - d_mu)/D29, 6))
dlnr_dd = mp.diff(lambda t: mp.log(f(t) + mmu/me), D29)
show('0 reproduced: d ln(mu/e)/d delta', mp.nstr(dlnr_dd, 8))
show('0 shortfall error from mu/e', mp.nstr(rel_mue/dlnr_dd/D29, 4))

# ---------------------------------------------------------------- item 2(d): the amplitude carries it
r = mp.sqrt(mmu/me)
a_d = (r - 1)/(c[2] - r*c[1])
eps_d = a_d/mp.sqrt(2) - 1
dlnr_dlna = mp.diff(lambda aa: 2*mp.log((1 + aa*c[2])/(1 + aa*c[1])), mp.sqrt(2))*mp.sqrt(2)
tau_d = me*((1 + a_d*c[0])/(1 + a_d*c[1]))**2
tau_s2 = me*((1 + mp.sqrt(2)*c[0])/(1 + mp.sqrt(2)*c[1]))**2
Q_d = (1 + a_d**2/2)/3
show('2d eps (A = sqrt2 (1 + eps), delta = 2/9, mu/e exact)', mp.nstr(eps_d, 8))
show('2d d ln(mu/e)/d ln A', mp.nstr(dlnr_dlna, 8))
show('2d eps error from mu/e', mp.nstr(rel_mue/abs(dlnr_dlna), 4))
show('2d tau mass predicted (MeV)', mp.nstr(tau_d, 10))
show('2d tau: (pred - measured)/sigma', mp.nstr((tau_d - mtau)/dtau, 4))
show('2d Q - 2/3', mp.nstr(Q_d - mp.mpf(2)/3, 6))
show('2d (Q_measured - Q_d)/sigma', mp.nstr((Q_pole - Q_d)/dQ_dtau, 4))
# for comparison: Koide alone (A = sqrt2, phase from mu/e) and both put in
tau_koide = me*((1 + mp.sqrt(2)*mp.cos(d_mu))/(1 + mp.sqrt(2)*mp.cos(d_mu + 2*mp.pi/3)))**2
show('2d compare: tau from A = sqrt2 with fitted phase (Koide)', mp.nstr(tau_koide, 10))
show('2d compare: tau from A = sqrt2, delta = 2/9, m_e', mp.nstr(tau_s2, 10))
show('2d tau mass error needed to tell (d) from Koide (MeV)', mp.nstr(abs(tau_d - tau_koide), 4))
show('2d the same, relative', mp.nstr(abs(tau_d - tau_koide)/mtau, 4))

# ---------------------------------------------------------------- item 2(e): pole against running masses
def m_run(M, mu, al):
    return M/(1 + (al/mp.pi)*(1 + mp.mpf(3)/2*mp.log(mu/M)))

def alpha_run(mu):            # one loop, charged leptons only (quarks left out: a limit)
    inv = 1/alpha
    for m in (me, mmu, mtau):
        if mu > m:
            inv -= (2/(3*mp.pi))*mp.log(mu/m)
    return 1/inv

rows = []
for name, mu in (('m_e', me), ('m_mu', mmu), ('m_tau', mtau), ('m_Z', mp.mpf(91187.6)), ('1e19 MeV', mp.mpf('1e19'))):
    for mode in ('alpha fixed', 'alpha running'):
        al = alpha if mode == 'alpha fixed' else alpha_run(mu)
        ms = [m_run(M, mu, al) for M in (me, mmu, mtau)]
        aa, dd, QQ = fit(*ms)
        rows.append({'scale': name, 'mode': mode, 'mu/e rel. change': mp.nstr(ms[1]/ms[0]/(mmu/me) - 1, 6),
                     'A - sqrt2': mp.nstr(aa - mp.sqrt(2), 6), 'delta - 2/9': mp.nstr(dd - D29, 6),
                     'Q - 2/3': mp.nstr(QQ - mp.mpf(2)/3, 6)})
show('2e running masses at a common scale', rows)
shift1 = (3*alpha/(2*mp.pi))*mp.log(mmu/me)
need = (tau_s2*0 + ((1 + mp.sqrt(2)*c[2])/(1 + mp.sqrt(2)*c[1]))**2)/(mmu/me) - 1
show('2e one-loop shift of mu/e, first order (scale independent)', mp.nstr(shift1, 6))
show('2e needed shift of mu/e (form at 2/9, sqrt2 against measured)', mp.nstr(need, 6))
show('2e ratio one-loop / needed', mp.nstr(shift1/need, 6))
# each mass at its own scale
for mode in ('alpha fixed', 'alpha running'):
    ms = [m_run(M, M, alpha if mode == 'alpha fixed' else alpha_run(M)) for M in (me, mmu, mtau)]
    aa, dd, QQ = fit(*ms)
    show(f'2e m(m), {mode}: mu/e rel. change, A - sqrt2, delta - 2/9',
         [mp.nstr(ms[1]/ms[0]/(mmu/me) - 1, 6), mp.nstr(aa - mp.sqrt(2), 6), mp.nstr(dd - D29, 6)])
# a universal log term: the form holds for M_i (M_i/M_e)^cc ; one number cc from mu/e, one check on the tau
cc = mp.log(1 + need)/mp.log(mmu/me)
show('2e universal log coefficient needed, cc', mp.nstr(cc, 6))
show('2e cc / (3 alpha / 2 pi)', mp.nstr(cc/(3*alpha/(2*mp.pi)), 6))
show('2e cc / (alpha/pi)^2', mp.nstr(cc/(alpha/mp.pi)**2, 6))
tau_cc = mp.findroot(lambda Mt: Mt*(Mt/me)**cc - tau_s2, mtau)
show('2e tau predicted with cc (MeV), and (pred - meas)/sigma', [mp.nstr(tau_cc, 10), mp.nstr((tau_cc - mtau)/dtau, 4)])

# ---------------------------------------------------------------- item 4: other small numbers (memory)
ckm = mp.mpf('299792.458')
h = lambda vv: (mp.mpf(vv)/ckm)**2/2
short = (D29 - d_mu)/D29
cands = [
    ('Sun against the background, 369.82 km/s (CRY-1571, at source): beta^2/2', h(369.82)),
    ("year's mean for the Earth (CRY-1571)", mp.mpf('7.658e-7')),
    ('Sun about the Galaxy, 220 km/s (memory): beta^2/2', h(220)),
    ('Sun about the Galaxy, 240 km/s (memory): beta^2/2', h(240)),
    ('Galaxy against the background, about 550 km/s (memory): beta^2/2', h(550)),
    ('Local Group against the background, 627 km/s (memory): beta^2/2', h(627)),
    ('escape from the Galaxy at the Sun, about 540 km/s (memory): beta^2/2 = its potential', h(540)),
    ('background dipole, beta = 1.2336e-3 squared (memory)', (mp.mpf(369.82)/ckm)**2),
    ("Earth's orbit, 29.78 km/s: beta^2/2", h(29.78)),
    ("Sun's potential at the Earth, GM/rc^2 (memory)", mp.mpf('9.87e-9')),
    ("Sun's surface potential (memory)", mp.mpf('2.12e-6')),
    ("Earth's surface potential (memory)", mp.mpf('6.96e-10')),
    ('potential of the local supercluster, order (memory)', mp.mpf('1e-5')),
    ('2 alpha^3 (pure number; alpha from memory)', 2*alpha**3),
    ('alpha^3', alpha**3),
    ('(alpha/pi)^2', (alpha/mp.pi)**2),
    ('(m_e/m_p)^2 (memory)', (1/mp.mpf('1836.15267'))**2),
    ('alpha^2 m_e/m_mu', alpha**2*me/mmu),
]
lst = []
for nm, val in cands:
    lst.append({'what': nm, 'value': mp.nstr(val, 4), 'over shortfall': mp.nstr(val/short, 4),
                'within factor e': bool(abs(mp.log(val/short)) < 1), 'within 5 per cent': bool(abs(val/short - 1) < 0.05)})
show('4 candidates', lst)
show('4 count within a factor e', sum(1 for x_ in lst if x_['within factor e']))
# chance: N independent candidates, log-uniform over D decades, window +-3.5 per cent
for N in (6, 12, 18):
    for D in (2, 3, 4):
        p1 = 2*mp.mpf('0.035')/(D*mp.log(10))
        show(f'4 chance of a hit within 3.5 per cent, N={N}, decades={D}', mp.nstr(1 - (1 - p1)**N, 3))

json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
