"""run1643 part 2: what does the walk itself say about how a body marks? exact algebra + numerics. Writes results_part2.json"""
import numpy as np, json, sympy as sp, mpmath as mp
OUT = {}
th = sp.symbols('theta', real=True)
# --- (a) turn-back chance of S_theta (single link in)
def S4(t): return (np.cos(t) / 2) * np.ones((4, 4)) - np.exp(1j * t) * np.eye(4)
def S8(t): return (np.cos(t) / 4) * np.ones((8, 8)) - np.exp(1j * t) * np.eye(8)
chk = []
for t in (0.1, 0.5, 1.0, np.pi / 2):
    U4 = S4(t); U8 = S8(t)
    chk.append(dict(theta=t, unit4=float(abs(U4 @ U4.conj().T - np.eye(4)).max()), unit8=float(abs(U8 @ U8.conj().T - np.eye(8)).max()),
                    back4=float(abs(U4[0, 0]) ** 2), back4_formula=1 - 0.75 * np.cos(t) ** 2,
                    back8=float(abs(U8[0, 0]) ** 2), back8_formula=1 - 7 / 16 * np.cos(t) ** 2,
                    excess4=float(abs(U4[0, 0]) ** 2 - 0.25), excess8=float(abs(U8[0, 0]) ** 2 - 9 / 16),
                    excess4_formula=0.75 * np.sin(t) ** 2, excess8_formula=7 / 16 * np.sin(t) ** 2,
                    rest_state_exit_weight_4=float(abs((U4 @ (np.ones(4) / 2))[0]) ** 2), rest_state_exit_weight_8=float(abs((U8 @ (np.ones(8) / np.sqrt(8)))[0]) ** 2),
                    normalised_excess4=float((abs(U4[0, 0]) ** 2 - 0.25) / 0.75), normalised_excess8=float((abs(U8[0, 0]) ** 2 - 9 / 16) / (7 / 16)), sin2=float(np.sin(t) ** 2)))
OUT['a_turn_back'] = chk
# --- run1628's 8-link walk (mass = hop phase nu, scattering S8 untouched): single-link turn-back is 9/16 for every nu; rest eigenvector link weights
S8m = np.ones((8, 8)) / 4 - np.eye(8)
Pi = np.zeros((8, 8))
for l in range(8): Pi[(l + 4) % 8, l] = 1
rows = []
for nu in (0.1, 0.3, 0.6, 1.0, np.pi / 2):
    p = -nu * np.ones(4)                                    # k = 0: p_i = k.s_i - nu
    q = np.concatenate([p, -p]); D = np.diag(np.exp(-1j * q))
    U = Pi @ D @ S8m
    lam, V = np.linalg.eig(U)
    w = np.arccos(np.mean(np.cos(p)))
    b = np.argmin(abs(lam - np.exp(-1j * w))); v = V[:, b]; v /= np.linalg.norm(v)
    b2 = np.argmin(abs(lam - np.exp(1j * w))); v2 = V[:, b2]; v2 /= np.linalg.norm(v2)
    rows.append(dict(nu=nu, back_prob_single_link=float(abs(S8m[0, 0]) ** 2), P_fwd_band_e_minus_iw=float((abs(v[:4]) ** 2).sum()), P_bwd_band_e_minus_iw=float((abs(v[4:]) ** 2).sum()),
                     P_fwd_other_band=float((abs(v2[:4]) ** 2).sum()), omega=float(w)))
OUT['a_run1628_walk_rest'] = rows
# --- (b) beat: relative phase per application of S_theta (time part vs space part), including the massless -1
rel = []
for t in (0.1, 0.3, np.pi / 4, np.pi / 2):
    et = np.exp(-1j * t); es = -np.exp(1j * t)
    ph = np.angle(es / et) % (2 * np.pi)
    rel.append(dict(theta=t, relative_phase_space_over_time=float(ph), minus_pi=float((ph - np.pi) % (2 * np.pi)), two_theta=2 * t))
OUT['b_beat'] = rel
# --- G implied by each reading of m(nu) through M_cube = 6 q/(pi(1 + q kappa)) for a chance q per arriving tick; M_ax = 2 M_cube; G = M_ax/nu
G0 = float(mp.gamma(mp.mpf(1) / 4) ** 4 / (4 * mp.pi ** 3)); kappa = 3 * G0 - 2
def Max(q): return 2 * 6 * q / (np.pi * (1 + q * kappa))
tab = []
for nu in (0.01, 0.05, 0.1, 0.3, 0.6, 1.0, np.pi / 2):
    r = dict(nu=nu)
    for name, q in (('q=sin^2 nu (turn-back excess, normalised)', np.sin(nu) ** 2), ('q=2nu/pi (one mark per beat, per arriving tick)', 2 * nu / np.pi), ('q=sin nu (amplitude)', np.sin(nu)), ('q=nu/(pi/2)... same as beat', nu / (np.pi / 2))):
        r[name] = float(Max(q) / nu)
    Gd = 24 / (np.pi ** 2 * (3 * G0 - 1))
    q_star = np.pi * Gd * nu / (12 - np.pi * Gd * kappa * nu)
    r['q*(nu) of run1641 (universal G=(d))'] = float(q_star); r['M_ax/nu for q*'] = float(Max(q_star) / nu)
    tab.append(r)
OUT['G_table'] = tab
OUT['G0'] = G0; OUT['kappa'] = kappa; OUT['G_d'] = 24 / (np.pi ** 2 * (3 * G0 - 1)); OUT['G_a2_small'] = 24 / np.pi ** 2
json.dump(OUT, open('<local-path>', 'w'), indent=1)
for c in chk: print(c)
for r in rows: print(r)
for r in rel: print(r)
for r in tab: print({k: round(v, 5) for k, v in r.items()})
print(OUT['G_d'], OUT['G_a2_small'])
