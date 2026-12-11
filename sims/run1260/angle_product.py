"""Run 1260: the observer's angle a tick, alpha*omega (BOT-126), in the map's own terms.

Exact algebra with sympy where possible; small numbers with mpmath. Writes results.json.
Exploration only (the working rules, "Exploring").
"""
import json
import sympy as sp
import mpmath as mp

mp.mp.dps = 40
R = {}

a, w, u, phi, t, x, m, k, v = sp.symbols('alpha omega u phi t x m k v', real=True)
A = (1 - u) / 2   # share of ticks
W = (1 + u) / 2   # share of bits
P = sp.simplify(A * W)

# ---------- W1: the product in the map's terms ----------
w1 = {}
w1['aw_in_u'] = str(sp.factor(P))                                   # (1-u^2)/4
P_phi = P.subs(u, sp.tanh(phi))
w1['aw_minus_quarter_sech2'] = str(sp.simplify((P_phi - 1 / (4 * sp.cosh(phi) ** 2)).rewrite(sp.exp)))
clock = A / W
ruler = (2 * W) ** 2                                                 # (1+u)^2, BOD-057's ruler
w1['aw_minus_clock_ruler_over_4'] = str(sp.simplify(P - clock * ruler / 4))
w1['clock_is_exp_m2phi'] = str(sp.simplify((clock.subs(u, sp.tanh(phi)) - sp.exp(-2 * phi)).rewrite(sp.exp)))
w1['inverse_aw_minus_clock_2_invclock'] = str(sp.simplify(1 / P - (clock + 2 + 1 / clock)))
tau = sp.sqrt(1 - u ** 2)                                            # proper time a tick, STA-011
w1['aw_minus_tau2_over_4'] = str(sp.simplify(P - tau ** 2 / 4))
w1['du_dphi_over_4_minus_aw'] = str(sp.simplify(sp.diff(sp.tanh(phi), phi) / 4 - P_phi).rewrite(sp.exp).simplify())
# Rungs: alpha = t - |x|, omega = t + |x|; product = t^2 - x^2 (the four numbers' determinant)
w1['rungs_product_minus_det'] = str(sp.expand((t - x) * (t + x) - (t ** 2 - x ** 2)))
# mixed meetings of one chi with itself (Rungs, two same-direction chi): alpha_a*omega_b + alpha_b*omega_a
ua, ub = sp.symbols('u_a u_b', real=True)
mixed = ((1 - ua) / 2) * ((1 + ub) / 2) + ((1 - ub) / 2) * ((1 + ua) / 2)
w1['mixed_meetings_two_chi'] = str(sp.factor(mixed))                # (1 - ua ub)/2
w1['mixed_meetings_one_chi_over_aw'] = str(sp.simplify(mixed.subs(ub, ua) / P.subs(u, ua)))  # 2
# speed of two amounts f, b (BOD-002): shares of the thing are b/(f+b), f/(f+b)
f, b = sp.symbols('f b', positive=True)
w1['thing_product_times_total_sq_minus_fb'] = str(sp.simplify((b / (f + b)) * (f / (f + b)) * (f + b) ** 2 - f * b))
R['W1'] = w1

# ---------- W2 / W7: empty space, caps, units ----------
w2 = {}
w2['aw_far'] = str(P.subs(u, 0))
w2['aw_max_at'] = str(sp.solve(sp.diff(P, u), u))
w2['aw_at_horizon_u1'] = str(P.subs(u, 1))
# walk: cos E = cos m cos k. Heaviest body m = pi/2: E = pi/2 at every k, group speed 0
E = sp.acos(sp.cos(m) * sp.cos(k))
vg = sp.simplify(sp.diff(E, k))
w2['heaviest_E'] = str(sp.simplify(E.subs(m, sp.pi / 2)))
w2['heaviest_group_speed'] = str(sp.simplify(vg.subs(m, sp.pi / 2)))
# thing's own product (1 - v^2)/4 against E in turns (E/2pi) and in radians, for a few m at k = 0
rows = []
for mm in [sp.pi / 2, sp.pi / 4, sp.pi / 6, sp.Rational(1, 4), sp.Rational(1, 10)]:
    rows.append({'m': str(mm), 'E_at_rest_rad': float(mm), 'E_at_rest_turns': float(mm / (2 * sp.pi)),
                 'thing_product_at_rest': 0.25})
w2['rest_table'] = rows
w2['units'] = {
    'radius_far': '1/4 rad a tick; closes never (1/4 / 2pi not a fraction)',
    'circ_far': '1/4 turn = pi/2 rad a tick; closes after 4 ticks',
    'radius_thirds': '2/9 rad a tick; never closes',
    'circ_thirds': '2/9 turn = 4pi/9 rad a tick; closes after 9 ticks (two turns)',
}
# where would a bounce close: (pi/2)/n = aw radians -> n = pi/(2 aw)
w2['bounce_n_far_radius'] = float(mp.pi / (2 * mp.mpf(1) / 4))     # 2 pi
w2['bounce_n_thirds_radius'] = float(mp.pi / (2 * mp.mpf(2) / 9))  # 9 pi / 4
w2['bounce_n_far_circ'] = 1   # a quarter turn a tick is the bounce every tick (n = 1)
w2['bounce_n_thirds_circ'] = str(sp.Rational(1, 4) / sp.Rational(2, 9))  # 9/8: not whole
R['W2_W7'] = w2

# ---------- W3: the thirds ----------
w3 = {}
uu = sp.Rational(1, 3)
w3['u'] = str(uu)
w3['aw'] = str(P.subs(u, uu))
w3['rapidity'] = str(sp.simplify(sp.atanh(uu).rewrite(sp.log)))
w3['clock_alpha_over_omega'] = str(clock.subs(u, uu))
w3['proper_time_a_tick'] = str(sp.nsimplify(tau.subs(u, uu)))
w3['two_root_aw'] = str(sp.nsimplify(2 * sp.sqrt(P.subs(u, uu))))
w3['aw_equals_2u2_only_at'] = str(sp.solve(sp.Eq(P, 2 * u ** 2), u))
w3['ln2_minus_2atanh_third'] = str(sp.simplify(sp.log(2) - 2 * sp.atanh(sp.Rational(1, 3)).rewrite(sp.log)))
R['W3'] = w3

# ---------- W4: falling ----------
w4 = {}
eps = sp.symbols('epsilon', real=True)
w4['aw_series_u'] = str(sp.series(P, u, 0, 4))
w4['clock_series_u'] = str(sp.series(clock, u, 0, 3))
w4['root_series_u'] = str(sp.series(2 * sp.sqrt(P), u, 0, 4))
# a body whose phase rate follows a place quantity Q(u): pull ~ -dQ/du * u'
w4['dQ_du_clock_at0'] = str(sp.diff(clock, u).subs(u, 0))          # -2: first order
w4['dQ_du_4aw_at_u'] = str(sp.diff(4 * P, u))                     # -2u: vanishes at u=0
w4['ratio_pull_4aw_to_clock'] = str(sp.simplify(sp.diff(4 * P, u) / sp.diff(clock, u)))  # u (1+u)^2
# near all bits: alpha -> 0, product against clock
al = sp.symbols('a', positive=True)
w4['aw_over_clock_exact'] = str(sp.simplify((al * (1 - al)) / (al / (1 - al))))  # (1-a)^2 = omega^2
# BOD-057 identities in the angle: rate R = mu*alpha/omega; forced = mu/(2 omega)^2 = R/(4 aw)
mu = sp.symbols('mu', positive=True)
Rate = mu * A / W
forced = mu / (2 * W) ** 2
w4['forced_minus_rate_over_4aw'] = str(sp.simplify(forced - Rate / (4 * P)))
# marks per radian of the observer's angle if one mark a bounce (rate) a tick, angle aw a tick
w4['marks_per_radian'] = str(sp.simplify(Rate / P))
w4['forced_minus_quarter_marks_per_radian'] = str(sp.simplify(forced - (Rate / P) / 4))
# static cell mu*2alpha against rate times normalised angle 4aw (BOD-060's failed lead)
w4['static_over_rate'] = str(sp.simplify(mu * 2 * A / Rate))     # 2 omega = 1 + u
w4['per_bit_times_4aw_minus_static'] = str(sp.simplify(mu / (2 * W) * 4 * P - mu * 2 * A))
R['W4'] = w4

# ---------- W5: a moving body ----------
w5 = {}
# continuum check: phase along the path per tick, E - k v, for E = sqrt(m^2 + k^2)
Ec = sp.sqrt(m ** 2 + k ** 2)
vc = sp.diff(Ec, k)
w5['continuum_path_phase_minus_m_root'] = str(sp.simplify(Ec - k * vc - m * sp.sqrt(1 - vc ** 2)))
w5['continuum_E_minus_m_over_root'] = str(sp.simplify(Ec - m / sp.sqrt(1 - vc ** 2)))
# walk law, exact: cos E = cos m cos k. Small m,k series of (E - k v) - m sqrt(1 - v^2)
s = sp.symbols('s', positive=True)
Ew = sp.acos(sp.cos(s * m) * sp.cos(s * k))
vw = sp.diff(Ew, k) / s   # group speed dE/dk with k scaled: d/d(sk)
path = Ew - s * k * vw
root_form = s * m * sp.sqrt(1 - vw ** 2)
prod_form = s * m * (1 - vw ** 2)
ser = lambda e: sp.simplify(sp.series(e, s, 0, 4).removeO())
w5['walk_path_minus_m_root_series_s3'] = str(ser(path - root_form))
w5['walk_path_minus_m_product_series_s3'] = str(ser(path - prod_form))
# numbers on the walk at m = 0.3, a few k
num = []
for mm, kk in [(0.3, 0.1), (0.3, 0.3), (0.3, 0.6), (0.1, 0.1), (1.0, 0.5)]:
    Em = mp.acos(mp.cos(mm) * mp.cos(kk))
    vv = mp.cos(mm) * mp.sin(kk) / mp.sin(Em)
    pth = Em - kk * vv
    num.append({'m': mm, 'k': kk, 'v': float(vv), 'E': float(Em), 'path_phase': float(pth),
                'm_root': float(mm * mp.sqrt(1 - vv ** 2)), 'm_prod': float(mm * (1 - vv ** 2)),
                'E_over_m_gamma': float(Em / (mm / mp.sqrt(1 - vv ** 2)))})
w5['walk_numbers'] = num
# the product in the observer's own ticks: aw / (2 sqrt(aw)) = sqrt(aw)/2
w5['own_tick_angle_minus_root_over_2'] = str(sp.simplify(P / tau - sp.sqrt(P) / 2))
R['W5'] = w5

# ---------- W6: where the bits show ----------
w6 = {}
w6['ticks_per_radian'] = '1/(aw) = alpha/omega + 2 + omega/alpha = 4 cosh^2 phi (exact, W1)'
tab = []
for ph in [0, 0.5, 1, 2, 3, mp.pi, 5, 10]:
    ph = mp.mpf(ph)
    awv = 1 / (4 * mp.cosh(ph) ** 2)
    tab.append({'phi': float(ph), 'u': float(mp.tanh(ph)), 'aw': float(awv),
                'clock': float(mp.e ** (-2 * ph)), 'aw_over_clock': float(awv / mp.e ** (-2 * ph)),
                'ticks_per_radian': float(1 / awv), 'ticks_per_turn': float(2 * mp.pi / awv)})
w6['table'] = tab
w6['aw_minus_exp_m2phi_series'] = 'aw = e^{-2phi} - 2 e^{-4phi} + 3 e^{-6phi} - ... (sech^2/4 expansion)'
w6['aw_exp_series_check'] = str(sp.series((1 / (4 * sp.cosh(phi) ** 2)).rewrite(sp.exp).subs(sp.exp(-phi), sp.Symbol('q')), phi, sp.oo, 3)) if False else 'by hand: 1/(4cosh^2) = q/(1+q)^2, q = e^{-2phi}'
qq = sp.symbols('q', positive=True)
w6['q_form_check'] = str(sp.simplify(qq / (1 + qq) ** 2 - (1 / (4 * sp.cosh(phi) ** 2)).subs(phi, -sp.log(qq) / 2)))
w6['q_series'] = str(sp.series(qq / (1 + qq) ** 2, qq, 0, 4))
# Rungs: alpha = t - |x| <= omega = t + |x|; all ticks (omega = 0) needs t = -|x|
w6['all_ticks_needs'] = 'omega = t + |x| = 0 needs t <= 0: no cell chi with positive budget reaches it'
# a reader gaining rapidity g a tick from phi=0: total angle = int_0^inf 1/(4 cosh^2(g t)) dt = 1/(4g)
g, T = sp.symbols('g T', positive=True)
w6['reader_angle_0_to_T'] = str(sp.simplify(sp.integrate(1 / (4 * sp.cosh(g * t) ** 2), (t, 0, T))))
w6['reader_angle_0_to_inf'] = str(sp.limit(sp.tanh(g * T) / (4 * g), T, sp.oo))
R['W6'] = w6

with open('<local-path>', 'w') as fh:
    json.dump(R, fh, indent=1, default=str)
print(json.dumps(R, indent=1, default=str))
