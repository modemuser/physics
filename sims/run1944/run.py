"""Run 1944: two temperatures: the cold start read on the measured side.

Observer's side (readings of clock, ruler, radiation temperature); the counted side is named where used.
Measured values are GUIDES, each labelled.  sympy for the exact parts, mpmath for the numbers.
"""
import json
import os
import sys

import mpmath as mp
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
OUT = []
RES = {}


def say(*a):
    s = " ".join(str(x) for x in a)
    OUT.append(s)
    print(s)


w, c, tau, t = sp.symbols("omega c tau t", positive=True)
al = 1 - w
N = al / w
psi = 2 * w

# ---------------------------------------------------------------- item 1
say("=== ITEM 1: definitions and the radiation temperature under each reading")
say("T_c: 1/T_c = ln(alpha/omega) = ln N (CRY-1382, Lean; counted side)")
say("N = alpha/omega = exp(-2 phi) (CRY-1312); psi = 2 omega, ruler psi^2 (CRY-640, CRY-1510)")
say("clock ratio N1/N2 = exp(2(phi2 - phi1)) (CRY-1356, Lean); E := m N per tick, local frequency E/N (CRY-1356)")
phi = -sp.log(N) / 2
assert sp.simplify(sp.exp(-2 * phi) - N) == 0
# static rule: far frequency E per tick kept; local frequency per own time = E/N: T_local N = const (Tolman)
# on the cold start: N_then > N_now
wt, wn = sp.Rational(1, 1101), sp.Rational(1, 2)
Nthen, Nnow = N.subs(w, wt), N.subs(w, wn)
say("example omega_then = 1/1101, omega_now = 1/2: N_then =", Nthen, " N_now =", Nnow)
say("  records' static rule nu_obs/nu_em = N_em/N_obs =", Nthen / Nnow, "> 1: a BLUEshift (1 + z = N_obs/N_em =", Nnow / Nthen, ")")
say("  the proposal's 1 + z = N_then/N_now =", Nthen / Nnow, ": the same number with the opposite meaning")
# photon at a place: coordinate speed N/psi^2 per tick; comoving wave number k kept in a homogeneous history
k = sp.symbols("k", positive=True)
phase_per_tick = k * N / psi**2
lam_places = 2 * sp.pi * psi**2 / k           # wavelength in places (ruler psi^2 per unit of coordinate)
clocks = {"ticks": sp.Integer(1), "own time per tick (alpha)": al, "event time (N)": N, "events counted (omega)": w}
say("photon of comoving wave number k: phase per tick k N/psi^2; wavelength 2 pi psi^2/k places")
for name, rate in clocks.items():
    f = sp.simplify(phase_per_tick / rate)
    v = sp.simplify(f * lam_places / (2 * sp.pi))
    say(f"  clock {name:28s}: local frequency = {sp.factor(f)};  frequency x wavelength/(2 pi) = {sp.factor(v)}")
RES["local_light_speed_one_only_for"] = "event time d tau = N dt"
readings = {
    "N (the proposal)": N,
    "1/N (records' static rule, E per tick kept)": 1 / N,
    "N psi = 2 alpha": N * psi,
    "1/psi": 1 / psi,
    "1/psi^2 (ruler; CRY-1398, CRY-1405)": 1 / psi**2,
}
say("T_rad up to a constant, at omega -> 0, 1/1101, 1/2, and as a function of N:")
Ns = sp.symbols("N", positive=True)
for name, T in readings.items():
    lim0 = sp.limit(T, w, 0, "+")
    TN = sp.simplify(T.subs(w, 1 / (1 + Ns)))
    say(f"  T ~ {name:45s} omega->0: {lim0};  at 1/1101: {sp.nsimplify(T.subs(w, wt))};  at 1/2: {T.subs(w, wn)};  = {TN}")
say("map between the two temperatures on the ruler reading: T_rad/T_0 = ((1 + N)/(1 + N_0))^2, N = exp(1/T_c)")

# ---------------------------------------------------------------- item 2
say("")
say("=== ITEM 2: the history in the observer's own time")
say("law in ticks: d omega/dt = c alpha omega.  With d tau = alpha^r omega^s dt: d omega/d tau = c alpha^A omega^B, A = 1 - r, B = 1 - s")
times = {  # name: (A, B, closed form omega(tau) with omega = 1/2 at tau = 0)
    "ticks t": (1, 1, 1 / (1 + sp.exp(-c * tau))),
    "(i) own time per tick, d tau = alpha dt": (0, 1, sp.exp(c * tau) / 2),
    "(ii) event time, d tau = N dt": (0, 2, 1 / (2 - c * tau)),
    "(iii) events counted, dn = omega dt": (1, 0, 1 - sp.exp(-c * tau) / 2),
}
lengths = {"psi": (1, 0), "psi^2": (2, 0), "1/N": (1, 1), "1/(N psi)": (0, 1)}  # a = omega^p alpha^-q (constants dropped)
for name, (A, B, closed) in times.items():
    ode = sp.simplify(sp.diff(closed, tau) - c * (1 - closed) ** A * closed**B)
    assert ode == 0 and closed.subs(tau, 0) == sp.Rational(1, 2), name
    say(f"  {name:42s}: omega(tau) = {closed}   [checked: solves the law, omega(0) = 1/2]")


def Dratio(A, B, p, q):
    a = w**p * al ** (-q)
    wdot = c * al**A * w**B
    H = sp.simplify(sp.diff(a, w) * wdot / a)
    D = sp.simplify(sp.diff(H, w) * wdot / H**2)
    return a, sp.factor(H), sp.simplify(D)


def crossing(D):
    sols = sp.solve(sp.Eq(D, -1), w)
    return [s for s in sols if s.is_real and 0 < s < 1]


table = {}
say("")
say("table: D = (dH/dtau)/H^2;  deceleration means D < -1;  measured (from memory): -2 radiation era, -3/2 matter era, about -0.47 today")
for tn, (A, B, _) in times.items():
    for ln, (p, q) in lengths.items():
        a, H, D = Dratio(A, B, p, q)
        d0 = sp.limit(D, w, 0, "+")
        dh = D.subs(w, sp.Rational(1, 2))
        d1 = sp.limit(D, w, 1, "-")
        cr = crossing(D)
        table[(tn, ln)] = dict(H=str(H), D=str(D), at0=str(d0), half=str(dh), at1=str(d1), crosses=[str(x) for x in cr])
        say(f"  {tn:42s} a = {ln:9s}: H = {str(H):28s} D = {str(D):24s} | 0: {str(d0):4s} 1/2: {str(dh):5s} 1: {str(d1):4s} crosses -1 at omega = {cr}")
RES["table"] = {f"{k[0]} | {k[1]}": v for k, v in table.items()}
a, H, D = Dratio(0, 2, 2, 0)
assert D == sp.Rational(1, 2) and sp.simplify(H - 2 * c * w) == 0
halves = [k for k, v in table.items() if v["D"] == "1/2"]
say("CRY-1410's +1/2 reproduced: H = 2 c omega, D = 1/2 for", halves)
# general formula of the prediction
A_, B_, p_, q_ = sp.symbols("A B p q")
agen = w**p_ * al ** (-q_)
wd = c * al**A_ * w**B_
Hg = sp.diff(agen, w) * wd / agen
Dg = sp.diff(Hg, w) * wd / Hg**2
pred = (-(A_ - 1) / al + (B_ - 1) / w + (q_ - p_) / (p_ * al + q_ * w)) * al * w / (p_ * al + q_ * w)
for vals in ((0.3, 1, 2, 2, 0), (0.7, 0, 1, 1, 1), (0.2, -1, 3, 0, 1), (0.55, 2, -1, 3, 2), (0.9, 0.5, 1.5, 1.2, 0.3)):
    sub = {w: vals[0], A_: vals[1], B_: vals[2], p_: vals[3], q_: vals[4], c: 1.7}
    assert abs(sp.N((Dg - pred).subs(sub))) < 1e-12, vals
say("general formula checked at five points (numerically; sympy did not simplify the symbolic powers): D = [-(A-1)/alpha + (B-1)/omega + (q-p)/(p alpha + q omega)] alpha omega/(p alpha + q omega)")
# the nearest cell, written out
say("nearest cell: events counted, a = 1/N: alpha = e^(-cn)/2, a = 2 e^(cn) - 1, H = c/omega = c (1 + 1/a), D = -alpha, q = -omega")

# ---------------------------------------------------------------- item 6 helper: scan of what would be demanded
say("")
say("=== SCAN (a guide, not a result): d tau = alpha^r omega^s dt, r, s in -2..2, four lengths")
hits = []
for r in range(-2, 3):
    for s in range(-2, 3):
        for ln, (p, q) in lengths.items():
            _, _, D = Dratio(1 - r, 1 - s, p, q)
            d0 = sp.limit(D, w, 0, "+")
            dh = D.subs(w, sp.Rational(1, 2))
            if d0 == -2 and -1 < dh < 0:
                hits.append((r, s, ln, str(D), str(dh), [str(x) for x in crossing(D)]))
for h in hits:
    say("  D(0) = -2 and -1 < D(1/2) < 0:  d tau = alpha^%d omega^%d dt, a = %s: D = %s, at 1/2: %s, crosses -1 at omega = %s" % h)
say("  members found:", len(hits), "of 100")
RES["scan_hits"] = hits

# ---------------------------------------------------------------- item 3
say("")
say("=== ITEM 3: epochs as shares, and H ~ T^k")
mp.mp.dps = 30
T0_K = mp.mpf("2.7255")            # from memory (FIRAS)
kB = mp.mpf("8.617333e-5")         # eV/K, from memory
T0 = T0_K * kB * mp.mpf("1e-6")    # MeV
H0 = mp.mpf("67.4") * mp.mpf("1e3") / mp.mpf("3.0857e22")   # 1/s; 67.4 km/s/Mpc from memory
hbar = mp.mpf("6.582120e-22")      # MeV s, from memory
MPl = mp.mpf("1.22089e22")         # MeV, from memory
gstar = mp.mpf("10.75")
Qnp = mp.mpf("1.29333")            # MeV, neutron-proton mass difference, from memory
tau_n = mp.mpf("878.3")            # s, PDG, read at source 2026-12-05 (pdgapi.lbl.gov/summaries/S017T, 878.3 +- 0.4)
Tnuc = mp.mpf("0.07")              # MeV, deuterium bottleneck, from memory (crude)
epochs = {"recombination (z = 1100, from memory)": mp.mpf(1101), "equality (z = 3400, from memory)": mp.mpf(3401),
          "nucleosynthesis T = 1 MeV": 1 / T0, "nucleosynthesis T = 0.07 MeV": Tnuc / T0}
say("T_0 = %.4e MeV (from memory); 1 MeV / T_0 = %.3e; 1 MeV / Planck energy = %.2e" % (T0, 1 / T0, 1 / MPl))


def omega_of_a(ln, a):   # a normalised to 1 at omega = 1/2
    if ln == "psi":
        return a / 2
    if ln == "psi^2":
        return mp.sqrt(a) / 2
    if ln == "1/N":
        return a / (1 + a)
    if ln == "1/(N psi)":
        return 1 - 1 / (2 * a) if a > mp.mpf(1) / 2 else None


for ln in lengths:
    for en, zz in epochs.items():
        om = omega_of_a(ln, 1 / zz)
        if om is None:
            say(f"  a = {ln:9s} {en:38s}: not reached (a >= 1/2 always: T_rad <= 2 T_0)")
        else:
            say(f"  a = {ln:9s} {en:38s}: omega = {mp.nstr(om, 5)}, N = {mp.nstr((1 - om) / om, 5)}, T_c = {mp.nstr(1 / mp.log((1 - om) / om), 4)}")
ks = {}
for (tn, ln), v in table.items():
    A, B, _ = times[tn]
    p, q = lengths[ln]
    if p == 0:
        ks[(tn, ln)] = None
        continue
    ks[(tn, ln)] = sp.nsimplify(-sp.limit(Dratio(A, B, p, q)[2], w, 0, "+"))
say("powers k in H ~ T^k at omega -> 0 with T ~ 1/a (k = -D(0); needed: 2):")
for (tn, ln), kk in ks.items():
    say(f"  {tn:42s} a = {ln:9s}: k = {kk if kk is not None else 'none (a does not go to 0)'}")
RES["k"] = {f"{a} | {b}": (str(v) if v is not None else None) for (a, b), v in ks.items()}

# ---------------------------------------------------------------- item 4
say("")
say("=== ITEM 4: the helium fraction by the standard freeze-out estimate (crude)")
Hstd = lambda T: mp.mpf("1.66") * mp.sqrt(gstar) * T**2 / MPl / hbar      # 1/s, T in MeV
say("standard H(1 MeV) = %.4f /s; H_0 (from memory) = %.3e /s" % (Hstd(1), H0))


def Y_from(Tf, dt):
    x = mp.e ** (-Qnp / Tf) * mp.e ** (-dt / tau_n)
    return 2 * x / (1 + x), x


def std_Y(Tf):
    dt = 1 / (2 * Hstd(Tnuc)) - 1 / (2 * Hstd(Tf))
    return Y_from(Tf, dt)[0]


Tf_std = mp.findroot(lambda T: std_Y(T) - mp.mpf("0.245"), mp.mpf("0.75"))   # 0.245: measured, from memory
G0 = Hstd(Tf_std) / Tf_std**5
say("calibration: weak rate Gamma = G0 T^5 with G0 = %.4f /s/MeV^5 so that the standard history gives Y = 0.245 (T_f = %.4f MeV)" % (G0, Tf_std))
RES["helium"] = {}
for (tn, ln), v in table.items():
    A, B, _ = times[tn]
    p, q = lengths[ln]
    if p == 0:
        say(f"  {tn:42s} a = {ln:9s}: T_rad never exceeds 2 T_0: no nucleosynthesis at all")
        RES["helium"][f"{tn} | {ln}"] = "no hot phase"
        continue
    Hsym = Dratio(A, B, p, q)[1]
    Hhalf = Hsym.subs(w, sp.Rational(1, 2))
    Hf = sp.lambdify(w, sp.simplify(Hsym / Hhalf), "mpmath")
    Hfw = lambda T, Hf=Hf, ln=ln: H0 * Hf(omega_of_a(ln, T0 / T))
    H1 = Hfw(mp.mpf(1))
    g = lambda lT: mp.log(G0) + 5 * lT - mp.log(Hfw(mp.e**lT))
    # freeze-out: Gamma = H; search between T_0 and 100 MeV
    lo, hi = mp.log(T0 * 10), mp.log(mp.mpf(100))
    if g(lo) * g(hi) > 0:
        Tf = None
    else:
        Tf = mp.e ** mp.findroot(g, (lo, hi), solver="anderson")
    if Tf is None:
        txt = "no freeze-out between 10 T_0 and 100 MeV"
        Y = None
    elif Tf <= Tnuc:
        x = mp.e ** (-Qnp / Tnuc)
        Y = 2 * x / (1 + x)
        txt = "T_f = %.3e MeV < 0.07 MeV: still in weak equilibrium when nuclei can form: n/p = e^(-Q/0.07) = %.2e, Y = %.2e" % (Tf, x, Y)
    else:
        dt = mp.quad(lambda lT: 1 / Hfw(mp.e**lT), [mp.log(Tnuc), mp.log(Tf)])
        Y, x = Y_from(Tf, dt)
        txt = "T_f = %.3e MeV, time to 0.07 MeV = %.3e s, n/p = %.2e, Y = %.2e" % (Tf, dt, x, Y)
    say(f"  {tn:42s} a = {ln:9s}: H(1 MeV) = {mp.nstr(H1, 3)} /s (standard/this = {mp.nstr(Hstd(1) / H1, 3)}); {txt}")
    RES["helium"][f"{tn} | {ln}"] = dict(H_1MeV=float(H1), Tf=(float(Tf) if Tf else None), Y=(float(Y) if Y is not None else None))
say("guide: the nearest cell has H_0 t_0 = 2 ln 2 = %.4f with now at omega = 1/2; measured about 0.95 (from memory: 13.8 Gyr, 67.4 km/s/Mpc)" % (2 * mp.log(2)))
say("       and H n' = -ln(alpha)/omega >= 1 for every omega (n' counted from the start)")


def improper(f):
    """integral of f d omega from 0 to 1/2, in units of 1/c, as the limit of the proper integral from eps."""
    eps = sp.symbols("eps", positive=True)
    val = sp.limit(sp.integrate(f, (w, eps, sp.Rational(1, 2))), eps, 0, "+")
    return "infinite" if val == sp.oo else f"({sp.simplify(val)})/c"


# ---------------------------------------------------------------- item 5
say("")
say("=== ITEM 5: observer time from omega = 0 to 1/2, the particle horizon, the first dots")
for tn, (A, B, _) in times.items():
    el = improper(1 / (al**A * w**B))
    say(f"  {tn:42s}: elapsed from omega = 0 to 1/2: {el}")
    for ln, (p, q) in lengths.items():
        a = (w**p * al ** (-q))
        hor = improper(sp.simplify(1 / (al**A * w**B * a)))
        say(f"      a = {ln:9s}: integral of d tau / a from the start: {hor}")
try:
    from physics import tick as TK
    from physics.e8 import ROOTS
    from collections import Counter, defaultdict
    for oname, order in (("standard order", TK.STANDARD_ORDER), ("literal order", TK.LITERAL_ORDER)):
        first = defaultdict(Counter)
        tot = Counter()
        for r in ROOTS:
            b = TK.bits(r, order)
            E = sum(1 for x in b if x == 0)
            ft = next(i for i, x in enumerate(b) if x != 0)
            first[(E, 30 - E)][ft] += 1
            tot[ft] += 1
        say(f"  counted side, {oname}: tick (0..29) of the first dot of each root, by class (E, Q):")
        for cl in sorted(first):
            say(f"     {cl}: {dict(sorted(first[cl].items()))}")
        say(f"     all 240: {dict(sorted(tot.items()))}; latest first dot at tick {max(tot)}")
        cum = 0
        line = []
        for i in range(max(tot) + 1):
            cum += tot.get(i, 0)
            line.append(f"{i}:{cum}")
        say("     roots that have had a dot by tick: " + " ".join(line))
        RES[f"first_dots_{oname}"] = {str(k): dict(v) for k, v in first.items()}
except Exception as e:  # noqa
    say("  core package not usable here:", repr(e))

with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(OUT) + "\n")
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=1, default=str)
