# Run 1945: the yearly wobble of the lepton masses under delta = (2/9)/gamma (the laboratory's speed
# against the frame of the cosmic background). Part A: the prediction; Part B numbers set against limits
# read at source (the limits themselves are typed in below with their sources; see lab_notes.md).
# Measured values are GUIDES. Run: .venv/bin/python sims/run1945/run.py
import os, json, datetime
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 40
out = {}
def P(*a):
    print(*a)

# ---------------------------------------------------------------- inputs (guides, with sources)
c = 299792.458                       # km/s, exact
V_SUN, V_SUN_ERR = 369.82, 0.11      # Planck 2018 I (arXiv 1807.06205), read at source
L_APEX, B_APEX = 264.021, 48.253     # galactic degrees, same source (errors 0.011, 0.005)
pdg = {}
for n in ("S003", "S004", "S035", "S016"):
    d = json.load(open(os.path.join(HERE, "pdg", n + ".json")))
    for p in d["summaries"]["properties"]:
        if p.get("pdg_values"):
            pdg[p["pdgid"]] = p["pdg_values"][0]
m_e, s_e = pdg["S003M"]["value"], pdg["S003M"]["error_positive"]
m_mu, s_mu = pdg["S004M"]["value"], pdg["S004M"]["error_positive"]
m_tau, s_tau = pdg["S035M"]["value"], pdg["S035M"]["error_positive"]
m_p = pdg["S016M"]["value"]
out["masses_MeV"] = dict(e=[m_e, s_e], mu=[m_mu, s_mu], tau=[m_tau, s_tau], p=m_p, source="pdgapi.lbl.gov/summaries, edition 2026")
P("masses (PDG service, 2026): e %.11f(%.1e) mu %.7f(%.1e) tau %.3f(%.3f) p %.5f" % (m_e, s_e, m_mu, s_mu, m_tau, s_tau, m_p))

# ---------------------------------------------------------------- 1. the laboratory's velocity through a year
def gal_unit(l, b):
    l, b = np.radians(l), np.radians(b)
    return np.array([np.cos(b) * np.cos(l), np.cos(b) * np.sin(l), np.sin(b)])
A_EQ2GAL = np.array([[-0.0548755604, -0.8734370902, -0.4838350155],
                     [0.4941094279, -0.4448296300, 0.7469822445],
                     [-0.8676661490, -0.1980763734, 0.4559837762]])   # J2000 equatorial -> galactic
apex_eq = A_EQ2GAL.T @ gal_unit(L_APEX, B_APEX)
eps = np.radians(23.439281)
R_EQ2ECL = np.array([[1, 0, 0], [0, np.cos(eps), np.sin(eps)], [0, -np.sin(eps), np.cos(eps)]])
apex_ecl = R_EQ2ECL @ apex_eq
ra = np.degrees(np.arctan2(apex_eq[1], apex_eq[0])) % 360
dec = np.degrees(np.arcsin(apex_eq[2]))
lam = np.degrees(np.arctan2(apex_ecl[1], apex_ecl[0])) % 360
bet = np.degrees(np.arcsin(apex_ecl[2]))
P("apex: RA %.3f dec %.3f deg; ecliptic longitude %.3f latitude %.3f deg" % (ra, dec, lam, bet))
out["apex"] = dict(ra=ra, dec=dec, ecl_lon=lam, ecl_lat=bet)

AU = 149597870.7                     # km
T_SID = 365.256363 * 86400           # s
T_ANOM = 365.259636                  # days
ECC = 0.0167086
VARPI = np.radians(102.947)          # heliocentric longitude of the Earth's perihelion
NA = 2 * np.pi * AU / T_SID          # 29.7847 km/s
T_PERI = datetime.datetime(2026, 1, 3, 17, 16)   # perihelion of 2026 (UT), from memory to the hour: only shifts dates by hours
LAT = 40.0
V_ROT_EQ = 2 * np.pi * 6378.137 / 86164.0905     # km/s at the equator
P("orbital n a = %.4f km/s; rotation at the equator %.4f, at %g N %.4f km/s" % (NA, V_ROT_EQ, LAT, V_ROT_EQ * np.cos(np.radians(LAT))))

def earth_velocity_ecl(days_from_peri, ecc=ECC):
    M = 2 * np.pi * days_from_peri / T_ANOM
    E = M.copy()
    for _ in range(30):
        E = E - (E - ecc * np.sin(E) - M) / (1 - ecc * np.cos(E))
    nu = 2 * np.arctan2(np.sqrt(1 + ecc) * np.sin(E / 2), np.sqrt(1 - ecc) * np.cos(E / 2))
    lon = VARPI + nu
    k = NA / np.sqrt(1 - ecc ** 2)
    return np.stack([-k * (np.sin(lon) + ecc * np.sin(VARPI)), k * (np.cos(lon) + ecc * np.cos(VARPI)), 0 * lon], axis=1)

def lab_speed(days, ecc=ECC, rot=True, lat=LAT):
    v = V_SUN * apex_ecl[None, :] + earth_velocity_ecl(days, ecc)
    if rot:
        jd = 2461044.21944 + days          # JD of 2026 Jan 3 17:16 UT
        lst = np.radians((280.46061837 + 360.98564736629 * (jd - 2451545.0)) % 360)   # longitude 0
        vr = V_ROT_EQ * np.cos(np.radians(lat))
        veq = np.stack([-vr * np.sin(lst), vr * np.cos(lst), 0 * lst], axis=1)
        v = v + veq @ R_EQ2ECL.T
    return np.linalg.norm(v, axis=1)

def date(days):
    return (T_PERI + datetime.timedelta(days=float(days))).strftime("%d %b %H:%M")

days = np.arange(0, T_ANOM, 1 / 144.0)      # ten-minute steps
res1 = {}
for name, kw in (("circular, no rotation (CRY-709)", dict(ecc=0.0, rot=False)),
                 ("eccentric, no rotation", dict(rot=False)),
                 ("eccentric, lab at 40 N", dict())):
    s = lab_speed(days, **kw)
    h = s ** 2 / (2 * c ** 2)
    i0, i1 = s.argmin(), s.argmax()
    res1[name] = dict(min=float(s.min()), max=float(s.max()), date_min=date(days[i0]), date_max=date(days[i1]),
                      mean_speed=float(s.mean()), rms=float(np.sqrt((s ** 2).mean())),
                      half_beta2_min=float(h.min()), half_beta2_max=float(h.max()), half_beta2_mean=float(h.mean()))
    P("%-34s min %.2f (%s) max %.2f (%s) mean %.2f rms %.2f; beta^2/2 %.4e .. %.4e mean %.4e" %
      (name, s.min(), date(days[i0]), s.max(), date(days[i1]), s.mean(), np.sqrt((s ** 2).mean()), h.min(), h.max(), h.mean()))
out["speed"] = res1

# harmonic content of beta^2/2 (eccentric, no rotation), phases measured from perihelion
s = lab_speed(days, rot=False)
h = s ** 2 / (2 * c ** 2)
w = 2 * np.pi * days / T_ANOM
G = np.stack([np.ones_like(w), np.cos(w), np.sin(w), np.cos(2 * w), np.sin(2 * w)], axis=1)
co = np.linalg.lstsq(G, h, rcond=None)[0]
a1 = np.hypot(co[1], co[2]); ph1 = np.arctan2(co[2], co[1]); a2 = np.hypot(co[3], co[4])
t_max1 = ph1 / (2 * np.pi) * T_ANOM % T_ANOM
P("beta^2/2 = %.4e + %.4e cos(2 pi (t - t1)/yr) + %.2e (half-yearly); t1 = %s (speed's yearly term largest); half peak-to-peak %.4e" %
  (co[0], a1, a2, date(t_max1), (h.max() - h.min()) / 2))
YEAR_MEAN, YEAR_AMP, HALFYEAR_AMP = float(co[0]), float(a1), float(a2)
out["half_beta2"] = dict(mean=YEAR_MEAN, yearly=YEAR_AMP, half_yearly=HALFYEAR_AMP, yearly_max_date=date(t_max1),
                         half_peak_to_peak=float((h.max() - h.min()) / 2),
                         cos_offset_to_perihelion=float(np.cos(ph1)))
# daily term at latitude LAT: amplitude V_eq v_rot / c^2, with V_eq the equatorial part of the total velocity
sr = lab_speed(days)
hr = sr ** 2 / (2 * c ** 2)
dd = hr - h
n_day = 144
amps = np.array([(dd[i:i + n_day].max() - dd[i:i + n_day].min()) / 2 for i in range(0, len(dd) - n_day, n_day)])
P("daily term of beta^2/2 at %g N: amplitude %.3e .. %.3e (through the year), mean %.3e; analytic V cos(dec) v_rot/c^2 = %.3e" %
  (LAT, amps.min(), amps.max(), amps.mean(), V_SUN * np.cos(np.radians(dec)) * V_ROT_EQ * np.cos(np.radians(LAT)) / c ** 2))
P("  daily maximum at local sidereal time %.2f h (east points at the apex's right ascension)" % (((ra - 90) % 360) / 15))
DAY_AMP = float(amps.mean())
out["half_beta2"]["daily_at_40N"] = [float(amps.min()), float(amps.max()), DAY_AMP]
out["half_beta2"]["daily_max_LST_h"] = ((ra - 90) % 360) / 15

# ---------------------------------------------------------------- 2. the masses: exact derivatives
d0 = mp.mpf(2) / 9
r2 = mp.sqrt(2)
def roots(delta, A=1):
    return [A * (1 + r2 * mp.cos(delta + 2 * mp.pi * k / 3)) for k in range(3)]
rt = roots(d0)
order = sorted(range(3), key=lambda k: rt[k])        # electron, muon, tau by size
names = ["e", "mu", "tau"]
kof = dict(zip(names, order))
P("k of (e, mu, tau) =", [kof[n] for n in names], " sqrt masses/A:", [mp.nstr(rt[kof[n]], 12) for n in names])
def dln(n, delta=d0):     # d ln m / d delta, exact form
    th = delta + 2 * mp.pi * kof[n] / 3
    return -2 * r2 * mp.sin(th) / (1 + r2 * mp.cos(th))
D = {n: dln(n) for n in names}
for n in names:
    P("d ln m_%s / d delta = %s ; d ln m_%s / d ln delta = %s" % (n, mp.nstr(D[n], 12), n, mp.nstr(D[n] * d0, 12)))
ratios = {"mu/e": D["mu"] - D["e"], "tau/mu": D["tau"] - D["mu"], "tau/e": D["tau"] - D["e"]}
for k, v in ratios.items():
    P("d ln(%s)/d delta = %s ; per d ln delta = %s" % (k, mp.nstr(v, 12), mp.nstr(v * d0, 12)))
# closed forms: sum sqrt = 3A, sum m = 6 A^2 for every delta
for dl in (d0, mp.mpf("0.1"), mp.mpf("1.7")):
    q = roots(dl)
    assert abs(sum(q) - 3) < mp.mpf(10) ** -35 and abs(sum(x ** 2 for x in q) - 6) < mp.mpf(10) ** -35
P("sum sqrt(m) = 3A and sum m = 6A^2 for every delta: the three 'what is held fixed' cases are one case")
P("mass-weighted mean of d ln m/d delta =", mp.nstr(sum(D[n] * rt[kof[n]] ** 2 for n in names) / 6, 5))
ratio_pred = {"mu/e": (rt[kof["mu"]] / rt[kof["e"]]) ** 2, "tau/mu": (rt[kof["tau"]] / rt[kof["mu"]]) ** 2}
out["dln_m_ddelta"] = {n: float(D[n]) for n in names}
out["dln_m_dlndelta"] = {n: float(D[n] * d0) for n in names}
out["dln_ratio_ddelta"] = {k: float(v) for k, v in ratios.items()}
out["dln_ratio_dlndelta"] = {k: float(v * d0) for k, v in ratios.items()}

# the shortfall from mu/e with the PDG masses
R_meas = mp.mpf(m_mu) / mp.mpf(m_e)
f = lambda dl: (roots(dl)[kof["mu"]] / roots(dl)[kof["e"]]) ** 2 - R_meas
d_fit = mp.findroot(f, d0)
sR = float(R_meas) * np.hypot(s_mu / m_mu, s_e / m_e)
s_d = sR / float(R_meas) / float(ratios["mu/e"])
short = float(1 - d_fit / d0); s_short = s_d / float(d0)
P("mu/e = %.7f(%.1e): delta = %s +- %.1e; relative shortfall %.4e +- %.1e" % (float(R_meas), sR, mp.nstr(d_fit, 11), s_d, short, s_short))
v_need = c * np.sqrt(2 * short)
P("speed needed for beta^2/2 = shortfall: %.2f km/s; Sun: beta^2/2 = %.4e (%.1f per cent low); year mean %.4e (%.2f per cent low, %.1f sigma of the masses' error)" %
  (v_need, V_SUN ** 2 / (2 * c ** 2), 100 * (1 - V_SUN ** 2 / (2 * c ** 2) / short), YEAR_MEAN, 100 * (1 - YEAR_MEAN / short), (short - YEAR_MEAN) / s_short))
# exact 1/gamma against 1 - beta^2/2
b2 = (V_SUN / c) ** 2
P("1/gamma against 1 - beta^2/2: difference %.2e (relative to delta)" % abs(np.sqrt(1 - b2) - (1 - b2 / 2)))
# when in the year is the speed the needed one, and the mean of cos over windows
i_need = np.where(np.diff(np.sign(s - v_need)))[0]
P("speed equals %.2f km/s on:" % v_need, [date(days[i]) for i in i_need])
out["shortfall"] = dict(delta=float(d_fit), rel=short, err=s_short, v_needed=float(v_need), sun=V_SUN ** 2 / (2 * c ** 2),
                        year_mean=YEAR_MEAN, gap_percent=100 * (1 - YEAR_MEAN / short), gap_sigma=(short - YEAR_MEAN) / s_short,
                        dates_needed=[date(days[i]) for i in i_need])
# error budget of the gap from the dipole's own error
P("the dipole's error 0.11 km/s moves beta^2/2 by %.1e" % (V_SUN * V_SUN_ERR / c ** 2))

# ---------------------------------------------------------------- 3. the predicted modulation
# delta = (2/9)(1 - beta^2/2): d ln delta = - d(beta^2/2)
P("\npredicted modulation (amplitude = coefficient of the yearly cosine; sign + means largest when the speed is largest, %s)" % date(t_max1))
pred = {}
for k, v in ratios.items():
    g = -float(v * d0)
    pred[k] = dict(yearly=g * YEAR_AMP, half_yearly=abs(g) * HALFYEAR_AMP, daily=abs(g) * DAY_AMP, half_p2p=abs(g) * out["half_beta2"]["half_peak_to_peak"])
    P("  ln(%s): yearly %+.4e (half peak-to-peak %.4e), half-yearly %.2e, daily at 40 N %.2e" % (k, g * YEAR_AMP, pred[k]["half_p2p"], pred[k]["half_yearly"], pred[k]["daily"]))
for n in names:
    g = -float(D[n] * d0)
    pred["m_" + n + " at fixed A"] = dict(yearly=g * YEAR_AMP, daily=abs(g) * DAY_AMP)
    P("  ln m_%s at fixed A (= fixed sum of masses = fixed sum of roots): yearly %+.4e, daily %.2e" % (n, g * YEAR_AMP, abs(g) * DAY_AMP))
t_min1 = (t_max1 + T_ANOM / 2) % T_ANOM
P("  mu/e largest %s (speed smallest), smallest %s; tau/mu the opposite; m_e (fixed A) largest %s" % (date(t_min1), date(t_max1), date(t_max1)))
out["prediction"] = pred
out["dates"] = dict(speed_max_yearly_term=date(t_max1), speed_min_yearly_term=date(t_min1))
AMU = abs(pred["mu/e"]["yearly"])       # yearly amplitude of ln(m_mu/m_e)
AME = abs(pred["m_e at fixed A"]["yearly"])
AMM = abs(pred["m_mu at fixed A"]["yearly"])

# ---------------------------------------------------------------- 4. observables
x = m_e / m_mu
obs = {}
# (a) muonium hyperfine, Fermi form: nu ~ alpha^2 R_inf (m_e/m_mu) (1 + m_e/m_mu)^-3, R_inf ~ m_e
k_hfs_mu = -1 + 3 * x / (1 + x)          # d ln nu / d ln m_mu at fixed m_e (clock in electron units)
k_hfs_e = 2 - 3 * x / (1 + x)            # d ln nu / d ln m_e at fixed m_mu, against a clock that does not move
NU_HFS = 4463302765.0                    # Hz, Liu et al. 1999 (abstract read earlier: notes/lookup-2026-12-01)
obs["muonium hyperfine"] = dict(dln_dln_mmu=k_hfs_mu, yearly_E=abs(k_hfs_mu) * AMU, yearly_E_Hz=abs(k_hfs_mu) * AMU * NU_HFS,
                                daily_E_Hz=abs(k_hfs_mu) * pred["mu/e"]["daily"] * NU_HFS)
# LAMPF's two lines at 1.7 T (Breit-Rabi), field held by proton resonance 72.320000 MHz (Hughes et al. 2001, read)
def lines(dm):                            # dm = d ln m_mu at fixed m_e, m_p, field
    nu_p = 72.320000e6
    lam_mu = 3.18334513                   # mu_mu/mu_p, Liu et al. 1999
    larm_mu = lam_mu * nu_p * (1 - dm)    # muon Larmor frequency ~ 1/m_mu
    dnu = NU_HFS * (1 + k_hfs_mu * dm)
    larm_e = 658.2106866 * nu_p * 1.00115965 / 1.00115965   # mu_e/mu_p x nu_p (free electron; bound-state g ignored)
    X = (larm_e + larm_mu) / dnu
    n12 = -larm_mu + dnu / 2 * ((1 + X) - np.sqrt(1 + X * X))
    n34 = +larm_mu + dnu / 2 * ((1 - X) + np.sqrt(1 + X * X))
    return n12, n34
n12, n34 = lines(0.0)
e_ = 1e-6
d12 = (lines(e_)[0] - lines(-e_)[0]) / (2 * e_); d34 = (lines(e_)[1] - lines(-e_)[1]) / (2 * e_)
P("\nmuonium at 1.7 T: nu12 = %.6f GHz, nu34 = %.6f GHz (measured 1.897539800, 2.565762965); d nu12/d ln m_mu = %.4e Hz, d nu34/d ln m_mu = %.4e Hz" % (n12 / 1e9, n34 / 1e9, d12, d34))
lat_lampf = 35.87
day_lampf = V_SUN * np.cos(np.radians(dec)) * V_ROT_EQ * np.cos(np.radians(lat_lampf)) / c ** 2
dm_day = float(ratios["mu/e"] * d0) * day_lampf
P("  Los Alamos (35.87 N): daily beta^2/2 amplitude %.3e -> ln m_mu %.3e -> nu12 %.1f Hz, nu34 %.1f Hz (same sign), sum %.1f Hz, difference %.1f Hz" %
  (day_lampf, dm_day, abs(d12) * dm_day, abs(d34) * dm_day, abs(d12 + d34) * dm_day, abs(d12 - d34) * dm_day))
P("  yearly: nu12 %.0f Hz, nu34 %.0f Hz amplitude (errors of the lines 35 and 43 Hz)" % (abs(d12) * AMU, abs(d34) * AMU))
obs["muonium lines at 1.7 T"] = dict(dnu12_dlnm=d12, dnu34_dlnm=d34, daily_nu12_Hz=abs(d12) * dm_day, daily_nu34_Hz=abs(d34) * dm_day,
                                      daily_diff_Hz=abs(d12 - d34) * dm_day, yearly_nu12_Hz=abs(d12) * AMU, yearly_nu34_Hz=abs(d34) * AMU)
# (b) 1S-2S of muonium: nu ~ R_inf / (1 + m_e/m_mu)
k_1s2s = x / (1 + x)
obs["muonium 1S-2S"] = dict(dln_dln_mmu=k_1s2s, yearly_E=k_1s2s * AMU, yearly_E_MHz=k_1s2s * AMU * 2455528941.0)
# (c) omega_a/omega_p ~ a_mu (m_p/m_mu) x constants; a_mu's own dependence on m_mu/m_e
alpha = 1 / 137.035999
da_dln = (alpha / np.pi) ** 2 / 3 / 1.16592e-3     # leading log of the electron loop: (1/3)(alpha/pi)^2 ln(m_mu/m_e)
obs["omega_a/omega_p"] = dict(dln_dln_mmu=-1 + da_dln, yearly_E=(1 - da_dln) * AMU, yearly_A=(1 - da_dln) * AMM, daily_E=(1 - da_dln) * pred["mu/e"]["daily"])
# (d) lifetime ~ 1/(G_F^2 m_mu^5) at fixed Fermi constant
obs["muon lifetime"] = dict(dln_dln_mmu=-5, yearly_E=5 * AMU, yearly_A=5 * AMM, yearly_E_ps=5 * AMU * 2196981.1)
# (e) muonic hydrogen: energies ~ reduced mass m_mu m_p/(m_mu + m_p) (Lamb shift roughly as its cube through the electron loop)
k_red = m_p / (m_mu + m_p)
obs["muonic atoms"] = dict(dln_dln_mmu_gross=k_red, yearly_E_gross=k_red * AMU, yearly_E_lamb_about=3 * k_red * AMU)
# (f) m_e against the proton
obs["m_e/m_p"] = dict(yearly_A=AME, yearly_E=0.0, daily_A=pred["m_e at fixed A"]["daily"])
P("\nobservables: yearly fractional amplitude; case E: m_e/m_p fixed, the muon and tau move; case A: the scale A fixed against the proton")
P("  ln(m_mu/m_p): case E %.3e, case A %.3e;  ln(m_e/m_p): case E 0, case A %.3e" % (AMU, AMM, AME))
for k, v in obs.items():
    P("  %-24s" % k, {a: (float("%.4g" % b)) for a, b in v.items()})
out["observables"] = obs

# ---------------------------------------------------------------- 5, 6. against the limits read at source
P("\nagainst published limits")
lim = {}
# Lange et al., PRL 126, 011102 (2021), arXiv 2010.06620 (abstract and text read): yearly cosine at perihelion phase
dPhi = 1.65e-10
k_mu_L, s_k_mu_L = 7e-8, 45e-8
A_cs, s_A_cs = -7e-18, 72e-18             # fitted yearly amplitude of nu(Yb+ E3)/nu(Cs)
cos_off = out["half_beta2"]["cos_offset_to_perihelion"]
pred_clock = AME * cos_off                # the part of the predicted swing in phase with the perihelion
lim["clocks"] = dict(pred_amplitude=AME, in_phase_with_perihelion=pred_clock, limit_from_coupling=[k_mu_L * dPhi, s_k_mu_L * dPhi],
                     direct_amplitude=[A_cs, s_A_cs], factor_1sigma=pred_clock / s_A_cs, factor_2sigma=pred_clock / (abs(A_cs) + 2 * s_A_cs),
                     factor_mcgrew=pred_clock / (9.4e-7 * dPhi))
P("  clocks: predicted ln(m_e/m_p) yearly %.3e, in phase with perihelion %.3e (cos %.3f); Lange 2021: Yb+/Cs amplitude (-7 +- 72)e-18; from the coupling (%.1f +- %.1f)e-17" %
  (AME, pred_clock, cos_off, k_mu_L * dPhi * 1e17, s_k_mu_L * dPhi * 1e17))
P("    prediction / 1 sigma = %.2e; prediction / (|A| + 2 sigma) = %.2e; against McGrew 2018 (9.4e-7 x 1.65e-10 = %.1e): %.1e" %
  (pred_clock / s_A_cs, pred_clock / (abs(A_cs) + 2 * s_A_cs), 9.4e-7 * dPhi, pred_clock / (9.4e-7 * dPhi)))
P("    daily term of ln(m_e/m_p), case A: %.2e" % pred["m_e at fixed A"]["daily"])
# what A would have to do: follow the electron
P("    escape: A moves so that m_e/m_p is fixed: d ln A = %+.3e x cos; then m_mu/m_p swings %.3e, m_tau/m_p %.3e" %
  (-pred["m_e at fixed A"]["yearly"] / 2, AMU, abs(pred["tau/e"]["yearly"])))

# Fermilab Run-2/3: R'_mu per run (PRL 131, 161802, arXiv 2308.06230, Table II, read): x 1e-3
runs = {"Run-2": (3.7073016, 0.0000013, datetime.datetime(2019, 3, 23), datetime.datetime(2019, 7, 5)),
        "Run-3a": (3.7072996, 0.0000011, None, None),
        "Run-3b": (3.7073029, 0.0000018, None, None)}
def mean_cos(t0, t1):       # mean over a window of cos(phase of ln m_mu), +1 where m_mu/m_e is largest
    n = int((t1 - t0).total_seconds() // 3600)
    tt = np.array([((t0 + datetime.timedelta(hours=i)) - T_PERI).total_seconds() / 86400 for i in range(n)])
    return float(np.mean(-np.cos(2 * np.pi * (tt - t_max1) / T_ANOM)))
c2 = mean_cos(datetime.datetime(2019, 3, 23), datetime.datetime(2019, 7, 5))
c3 = mean_cos(datetime.datetime(2019, 11, 25), datetime.datetime(2020, 3, 19))
c3a_lo = mean_cos(datetime.datetime(2019, 11, 25), datetime.datetime(2020, 2, 1))
c3a_hi = mean_cos(datetime.datetime(2019, 11, 25), datetime.datetime(2020, 3, 1))
c3b = mean_cos(datetime.datetime(2020, 2, 15), datetime.datetime(2020, 3, 19))
w3a, w3b = 1 / 1.1 ** 2, 1 / 1.8 ** 2
R3 = (3.7072996 * w3a + 3.7073029 * w3b) / (w3a + w3b); sR3 = 1 / np.sqrt(w3a + w3b) * 1e-6
obs32 = (R3 - 3.7073016) / 3.7073; s32 = np.hypot(sR3, 1.3e-6) / 3.7073
pre32 = -(c3 - c2) * (1 - da_dln) * AMU
obs3a2 = (3.7072996 - 3.7073016) / 3.7073; s3a2 = np.hypot(1.1e-6, 1.3e-6) / 3.7073
P("  storage ring: mean cos over Run-2 (23 Mar - 5 Jul 2019) %+.3f; Run-3 (25 Nov 2019 - 19 Mar 2020, uniform) %+.3f; Run-3a if it ends 1 Feb / 1 Mar: %+.3f / %+.3f; Run-3b (15 Feb - 19 Mar, assumed) %+.3f" % (c2, c3, c3a_lo, c3a_hi, c3b))
P("    R'(Run-3) - R'(Run-2): predicted %+.2f ppm, observed %+.2f +- %.2f ppm: %.1f sigma apart" % (pre32 * 1e6, obs32 * 1e6, s32 * 1e6, (pre32 - obs32) / s32))
for nm, ca in (("ends 1 Feb", c3a_lo), ("ends 1 Mar", c3a_hi)):
    pr = -(ca - c2) * (1 - da_dln) * AMU
    P("    R'(Run-3a, %s) - R'(Run-2): predicted %+.2f ppm, observed %+.2f +- %.2f ppm: %.1f sigma apart" % (nm, pr * 1e6, obs3a2 * 1e6, s3a2 * 1e6, (pr - obs3a2) / s3a2))
# the largest yearly amplitude the three points allow (uniform Run-3): fit R = R0 (1 - a cos)
a_fit = -obs32 / (c3 - c2); s_a = s32 / abs(c3 - c2)
P("    fitted yearly amplitude of ln m_mu with the predicted phase: (%+.2f +- %.2f) ppm against %.2f predicted: excluded by a factor %.1f at 2 sigma" %
  (a_fit * 1e6, s_a * 1e6, AMU * 1e6, AMU / (abs(a_fit) + 2 * s_a)))
lim["storage ring"] = dict(mean_cos_run2=c2, mean_cos_run3=c3, predicted_ppm=pre32 * 1e6, observed_ppm=obs32 * 1e6, err_ppm=s32 * 1e6,
                           sigma=(pre32 - obs32) / s32, fitted_amp_ppm=[a_fit * 1e6, s_a * 1e6], factor_2sigma=AMU / (abs(a_fit) + 2 * s_a))
# Brookhaven sidereal limits (Bennett et al. 2008, arXiv 0709.4670, read): amplitude of R at the sidereal period, 95 per cent
lat_bnl = 40.87
day_bnl = V_SUN * np.cos(np.radians(dec)) * V_ROT_EQ * np.cos(np.radians(lat_bnl)) / c ** 2
P("  Brookhaven: predicted sidereal amplitude of R %.3f ppm against limits 2.2 (mu+), 4.2 (mu-) ppm: a factor %.0f below" %
  (float(ratios["mu/e"] * d0) * day_bnl * 1e6, 2.2e-6 / (float(ratios["mu/e"] * d0) * day_bnl)))
lim["brookhaven sidereal"] = dict(pred_ppm=float(ratios["mu/e"] * d0) * day_bnl * 1e6, limit_ppm=2.2)
# muonium sidereal (Hughes et al. 2001, read): fitted amplitudes -4 +- 13 Hz (nu12), -13 +- 15 Hz (nu34); difference within 20 Hz
lim["muonium sidereal"] = dict(pred_nu12=abs(d12) * dm_day, pred_nu34=abs(d34) * dm_day, fit_nu12=[-4, 13], fit_nu34=[-13, 15])
# lifetime: two periods (MuLan; values read in notes/lookup-2026-12-01): 2196979.9(2.5) and 2196981.2(3.7) ps
P("  lifetime: full swing +-%.1f ps (case E); the two periods differ by 1.3 +- 4.5 ps; months not found" % (5 * AMU * 2196981.1))
out["limits"] = lim
json.dump(out, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=float)
P("\nwritten", os.path.join(HERE, "results.json"))
