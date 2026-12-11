"""Run 1767 parts 2 and 3: candidate angles for 2/9 in the boost picture; delta candidates and the mass ratios. Guide only."""
import json, itertools, sys
exec(open('<local-path>').read().split('if __name__')[0])
mp.mp.dps = 100
OUT = {}
two_pi = 2*mp.pi
rungs = {}
for n in (10, 11, 12, 13):
    order = orders(n)["bipartite"]
    R, loc = analyse(n, "bipartite", order, full=True, dps=100)
    mp.mp.dps = 100
    st = R["v+ compl: time-part norm, space-part norm, space/time"]
    ratio = mp.mpf(st[2])
    beta = mp.sqrt(ratio)
    lam = mp.mpf(R["lambda"]); r = mp.log(lam)
    eps8 = mp.mpf(R["pairing_share_E8"]); epsc = mp.mpf(R["pairing_share_complement"])
    rungs[n] = dict(lam=lam, r=r, beta=beta, gamma=1/mp.sqrt(1-beta**2), eta=mp.atanh(beta), phi=mp.atan(beta),
                    eps8=eps8, epsc=epsc, angles=[mp.mpf(a) for a in R["angles_over_2pi"]],
                    cyc=R["cyclotomic"], ratio=ratio)
    P(n, "lam", mp.nstr(lam, 15), "r", mp.nstr(r, 15), "beta", mp.nstr(beta, 12), "eps8", mp.nstr(eps8, 10))
OUT["rungs"] = {str(n): {k: (mp.nstr(v, 30) if not isinstance(v, (list, int)) and not isinstance(v, tuple) else
                          ([mp.nstr(x, 30) for x in v] if k == "angles" else str(v))) for k, v in d.items()} for n, d in rungs.items()}

# beta exact? minimal polynomial tests (algebraic degree guess) for beta^2, eps8, gamma
def minpoly_try(x, maxdeg=12, maxcoef=10**6):
    for d in range(1, maxdeg+1):
        rel = mp.findpoly(x, d, maxcoeff=maxcoef, maxsteps=100000, tol=mp.mpf(10)**-70)
        if rel: return d, rel
    return None
mpres = {}
for n, d in rungs.items():
    mpres[str(n)] = {"beta^2": str(minpoly_try(d["ratio"])), "eps8": str(minpoly_try(d["eps8"])), "lambda": str(minpoly_try(d["lam"], 12))}
    P(n, mpres[str(n)])
OUT["minpoly_tests"] = mpres

# ----- candidate angles -----
targets = {"2/9": mp.mpf(2)/9, "2/27": mp.mpf(2)/27, "2/3": mp.mpf(2)/3}
mults = {"1": 1, "1/2": mp.mpf(1)/2, "1/3": mp.mpf(1)/3, "1/9": mp.mpf(1)/9, "2": 2, "3": 3, "2/3": mp.mpf(2)/3, "3/2": mp.mpf(3)/2, "9": 9, "1/30": mp.mpf(1)/30, "30": 30}
bases = {}
for n, d in rungs.items():
    bases[f"E{n}.logLambda"] = d["r"]
    bases[f"E{n}.artanh(beta) tilt rapidity (=hyperbolic angle c+ to w)"] = d["eta"]
    bases[f"E{n}.arctan(beta) Euclid tilt angle"] = d["phi"]
    bases[f"E{n}.beta"] = d["beta"]; bases[f"E{n}.gamma-1"] = d["gamma"] - 1
    bases[f"E{n}.E8 pairing share"] = d["eps8"]; bases[f"E{n}.complement pairing share"] = d["epsc"]
    if 0 < d["eps8"] < 1:
        bases[f"E{n}.arccos(sqrt(eps8))"] = mp.acos(mp.sqrt(d["eps8"])); bases[f"E{n}.arcsin(sqrt(eps8))"] = mp.asin(mp.sqrt(d["eps8"]))
    for j, a in enumerate(d["angles"]):
        th = two_pi*a
        bases[f"E{n}.theta_{j+1} (rad)"] = th
        bases[f"E{n}.theta_{j+1} mod 2pi/3"] = th % (two_pi/3)
        bases[f"E{n}.2pi/3 - (theta_{j+1} mod 2pi/3)"] = two_pi/3 - th % (two_pi/3)
        bases[f"E{n}.theta_{j+1}/2pi"] = a
        bases[f"E{n}.theta_{j+1}/2pi mod 1/3"] = a % (mp.mpf(1)/3)
    for (i, j) in itertools.combinations(range(len(d["angles"])), 2):
        for s, sg in (("-", -1), ("+", 1)):
            th = two_pi*(d["angles"][i] + sg*d["angles"][j])
            bases[f"E{n}.theta_{i+1}{s}theta_{j+1} mod 2pi/3"] = th % (two_pi/3)
            bases[f"E{n}.|theta_{i+1}{s}theta_{j+1}| mod 2pi"] = abs(th) % two_pi
    # differences from the order-3 phase 2pi/3
    for j, a in enumerate(d["angles"]):
        bases[f"E{n}.theta_{j+1} - 2pi/3 (abs)"] = abs(two_pi*a - two_pi/3)
        bases[f"E{n}.theta_{j+1}/3"] = two_pi*a/3
# log-lambda ratios between rungs
for (a, b) in [(10, 11), (11, 12), (12, 13), (10, 12), (11, 13), (10, 13)]:
    bases[f"logLambda E{b} - E{a}"] = rungs[b]["r"] - rungs[a]["r"]
    bases[f"logLambda E{a}/E{b}"] = rungs[a]["r"]/rungs[b]["r"]
for n, d in rungs.items():
    bases[f"E{n}.logLambda / 30 (per third? day=30 ticks)"] = d["r"]/30
    bases[f"E{n}.logLambda/gamma"] = d["r"]/d["gamma"]; bases[f"E{n}.logLambda*gamma"] = d["r"]*d["gamma"]
tol = mp.mpf(10)**-3
hits = []; ncand = 0
for bn, bv in bases.items():
    for mn, mv in mults.items():
        v = bv*mv; ncand += 1
        for tn, tv in targets.items():
            if abs(v - tv) < tol: hits.append((bn, mn, tn, float(v), float(v - tv)))
OUT["n_candidates"] = ncand; OUT["hits"] = hits
P("candidates", ncand, "hits within 1e-3:", len(hits))
for h in hits: P(h)
# chance baseline: candidates are O(0.01..10); fraction landing within 1e-3 of one of three targets for values spread over (0,3):
import random
rnd = random.Random(3); trials = 200000; c = 0
vals = [float(abs(bv*mv)) for bv in bases.values() for mv in mults.values()]
vals = [x for x in vals if x < 7]
for _ in range(20):
    ch = 0
    for x in vals:
        pass
# empirical chance: density of the candidate values near the targets after random reshuffle of base scale
import math
exp_hits = 0.0
# model: candidate values log-uniform over [0.01, 7]; probability of hitting window 2e-3 around t is 2e-3/(t*ln(700))
for tn, tv in targets.items():
    exp_hits += ncand * (2e-3) / (float(tv) * math.log(700))
OUT["expected_chance_hits_loguniform"] = exp_hits; P("expected random hits (log-uniform model):", exp_hits)

# ----- exactness remarks (Lindemann) are in lab_notes; here the numeric near-hits for the headline quantities -----
head = {}
for n, d in rungs.items():
    head[n] = {"logLambda": float(d["r"]), "2/9-logLambda": float(mp.mpf(2)/9 - d["r"]), "tilt rapidity": float(d["eta"]),
               "beta": float(d["beta"]), "gamma": float(d["gamma"])}
OUT["headline"] = {str(k): v for k, v in head.items()}
for k, v in head.items(): P(k, v)

# ----- Part 3: delta candidates and mass ratios -----
def sig(delta): return [1 + mp.sqrt(2)*mp.cos(delta + two_pi*j/3) for j in range(3)]
def ratios(delta):
    s = sorted([x for x in sig(delta)], key=lambda x: abs(x))
    m = [x**2 for x in s]
    return m[1]/m[0], m[2]/m[0], s
d0 = mp.mpf(2)/9
mu0, tau0, s0 = ratios(d0); P("check at 2/9:", mp.nstr(mu0, 10), mp.nstr(tau0, 10), [mp.nstr(x, 8) for x in s0])
def delta_for(target_mu):
    f = lambda d: ratios(d)[0] - target_mu
    return mp.findroot(f, d0)
def delta_for_tau(target):
    f = lambda d: ratios(d)[1] - target
    return mp.findroot(f, d0)
dm = delta_for(mp.mpf("206.7683")); dt = delta_for_tau(mp.mpf("3477.23"))
OUT["delta_from_measured"] = {"mu/e=206.7683": mp.nstr(dm, 12), "tau/e=3477.23": mp.nstr(dt, 12), "mu_over_2/9": mp.nstr(dm/d0, 10), "tau_over_2/9": mp.nstr(dt/d0, 10),
   "note": "GUIDE only (measured numbers from the task, not fitted into anything)"}
P(OUT["delta_from_measured"])
cands = {}
for n, d in rungs.items():
    b, g = d["beta"], d["gamma"]
    c = {"2/9": d0, "2/9*gamma": d0*g, "2/9/gamma": d0/g,
         "aberration cos(phi')=(cos phi-beta)/(1-beta cos phi)": mp.acos((mp.cos(d0)-b)/(1-b*mp.cos(d0))),
         "aberration cos(phi')=(cos phi+beta)/(1+beta cos phi)": mp.acos((mp.cos(d0)+b)/(1+b*mp.cos(d0))),
         "2/9*Doppler sqrt((1+b)/(1-b))": d0*mp.sqrt((1+b)/(1-b)), "2/9*Doppler sqrt((1-b)/(1+b))": d0*mp.sqrt((1-b)/(1+b)),
         "2/9*(1-beta^2)": d0*(1-b**2), "2/9*gamma^2": d0*g**2, "2/9/gamma^2": d0/g**2}
    rows = {}
    for k, dv in c.items():
        m, t, _ = ratios(dv)
        rows[k] = {"delta": mp.nstr(dv, 12), "mu/e": mp.nstr(m, 10), "tau/e": mp.nstr(t, 10)}
    cands[str(n)] = {"beta": mp.nstr(b, 10), "gamma": mp.nstr(g, 10), "rows": rows}
OUT["delta_candidates"] = cands
for n in cands:
    P("E", n, cands[n]["beta"], cands[n]["gamma"])
    for k, v in cands[n]["rows"].items(): P("   ", k, v)
# sensitivity
h = mp.mpf(10)**-6
dmu = (ratios(d0+h)[0]-ratios(d0-h)[0])/(2*h); dta = (ratios(d0+h)[1]-ratios(d0-h)[1])/(2*h)
OUT["sensitivity"] = {"d(mu/e)/d delta": mp.nstr(dmu, 8), "d(tau/e)/d delta": mp.nstr(dta, 8)}
P(OUT["sensitivity"])
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
