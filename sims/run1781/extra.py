"""Run 1781: exact checks, the small-kappa limit, rules i/iii at z = 1, colour-blindness, one-scale fit."""
import json, sys
from fractions import Fraction as Fr
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
from stack import *
from mixlib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
hs = hub_signs(); order, Wi, m, f = tick_data(hs)
say("order used (hub, base.py): mirrors applied in node order (1-based)", [o+1 for o in order], "(9 = closing);"
    " one tick: (alpha,n) -> (W alpha, n + <alpha, theta>); thirty ticks: n -> n + <alpha, Tvec>")

# (a) exact: rule iia and iib at z = 1 (mean-free, mean nought) and z = -1 (D = (-1)^f), over QQ
nbr = [[j for j in range(N) if ADJ[i, j]] for i in range(N)]
def exact_solve(rule, zsign, key, meanfree):
    sg = [QQ(1) if (zsign == 1 or f[i] % 2 == 0) else QQ(-1) for i in range(N)]     # z^{-f} for z = +-1
    rows = []
    for i in range(N):
        row = [QQ(0)]*N; row[i] += 1
        for j in nbr[i]:
            if rule == 'iia': row[j] -= QQ(1, 56)*sg[j]
            else: row[j] -= QQ(1, 56)*sg[i]
        if zsign == 1:
            for j in range(N): row[j] += QQ(1, N)
        rows.append(row)
    s = [QQ(0)]*N
    for v in SOURCES[key]: s[idx[v]] += 1
    if meanfree:
        mu = sum(s)/N; s = [x - mu for x in s]
    c = DomainMatrix(rows, (N, N), QQ).lu_solve(DomainMatrix([[x] for x in s], (N, 1), QQ))
    return [c[i, 0].element for i in range(N)]
EX = {}
for rule in ('iia', 'iib'):
    for zsign in (1, -1):
        for key in ('S3', 'Su', 'Sd'):
            for mf in ((True,) if zsign == 1 else (True, False)):
                c = exact_solve(rule, zsign, key, mf)
                up = [c[idx[r]] for r in UP_ROOTS]; dn = [c[idx[r]] for r in DN_ROOTS]
                upo = [c[idx[neg(r)]] for r in UP_ROOTS]; dno = [c[idx[neg(r)]] for r in DN_ROOTS]
                say(f"  exact {rule} z={zsign:+d} {key} {'mf' if mf else 'raw'}: up {[str(x) for x in up]} opp {[str(x) for x in upo]};"
                    f" down {[str(x) for x in dn]} opp {[str(x) for x in dno]}")
                EX[f"{rule}|{zsign}|{key}|{mf}"] = dict(up=[str(x) for x in up], dn=[str(x) for x in dn], upo=[str(x) for x in upo], dno=[str(x) for x in dno])

# (b) conjugation: c_{conj z} = conj c_z
z = np.exp(2j/3)
for rule in ('iia', 'iib', 'i', 'iii'):
    c1 = solve(operator(rule, Wi, m, f, z), src_vec('S3', True)); c2 = solve(operator(rule, Wi, m, f, np.conj(z)), src_vec('S3', True))
    say(f"  conj check {rule}: max |c(conj z) - conj c(z)| = {np.abs(c2 - np.conj(c1)).max():.1e}")

# (c) small-kappa limit of rule iia, mean-free source: Re c -> c0 + mu f with mu = <f c0>/(3 * 3.75 * ... ) (derived by hand; check)
fvec = f.astype(float)
for key in ('S3', 'S4', 'Su', 'Sd'):
    s = src_vec(key, True)
    c0 = solve(operator('iia', Wi, m, f, 1.0), s, at_one=True).real
    mu_pred = -np.mean(fvec*c0)/(3*np.mean(fvec**2)/2)
    for kap in (1e-2, 1e-3, 1e-4):
        c = solve(operator('iia', Wi, m, f, np.exp(1j*kap)), s)
        mu_fit = np.linalg.lstsq(fvec[:, None], c.real - c0 - np.mean(c.real - c0), rcond=None)[0][0]
        resid = np.abs(c.real - c0 - np.mean(c.real - c0) - mu_fit*fvec).max()
        say(f"  small kappa {key} kappa={kap:g}: Re c - c0 = const + mu f with mu = {mu_fit:+.6f} (by hand {mu_pred:+.6f}),"
            f" residual {resid:.1e}; const {np.mean(c.real - c0):+.2e}; Im c * kappa on the up sides {np.round(c[[idx[r] for r in UP_ROOTS]].imag*kap, 5)}")

# (d) rules i and iii at z = 1: does the tick's W break P already?
for rule in ('i', 'iii'):
    for key in ('S3', 'Su', 'Sd'):
        c = solve(operator(rule, Wi, m, f, 1.0), src_vec(key, True), at_one=True)
        up, dn, upo, dno = sides(c)
        say(f"  z = 1, rule {rule}, {key}: up {np.round(up.real, 5)} dn {np.round(dn.real, 5)}; spread up {rel_spread(up):.3f} dn {rel_spread(dn):.3f}")
        for base in BASES:
            for rd in ('B modulus hop', 'C real hop'):
                r, hu, hd = ckm(up, dn, rd, base)
                say(f"       [{base}|{rd}] ({r['Vus']:.4f}, {r['Vcb']:.4f}, {r['Vub']:.5f}) score {score(r):.2f}")

# (e) colour: is c_z the same on a root and its colour images? (colour Weyl group = <s_1, s_3> on nodes 1, 3)
from common import refl_node
cw = [lambda v: refl_node(0, v), lambda v: refl_node(2, v)]
for rule in ('iia', 'iib', 'i', 'iii'):
    for zz, lab in ((1.0, 'z=1'), (np.exp(2j/3), 'kappa=2/3')):
        at1 = abs(zz - 1) < 1e-12
        c = solve(operator(rule, Wi, m, f, zz), src_vec('S3', True), at_one=at1)
        dev = max(abs(c[idx[g(v)]] - c[idx[v]]) for g in cw for v in R)
        devH = max(abs(c[idx[g(v)]] - c[idx[v]]) for g in cw for v in R if v in Hset)
        say(f"  colour-blind? {rule} {lab}: max over roots |c(s v) - c(v)| = {dev:.2e} (on the Higgs-shaped: {devH:.1e})")

# (f) headline with one free scale t (eta -> t eta), solved for |V_us| = 0.225
from scipy.optimize import brentq
c = solve(operator('iia', Wi, m, f, np.exp(2j/3)), src_vec('S3', True))
up, dn, upo, dno = sides(c)
for base in BASES:
    for rd in READINGS:
        hu, w = reading(up, rd); hd, _ = reading(dn, rd)
        def g(t):
            r = mixing(table(*BASES[base][0], sides_to_edges(1 + t*(hu - 1)), w), table(*BASES[base][1], sides_to_edges(1 + t*(hd - 1)), w))
            return r['Vus'] - 0.225
        ts = np.linspace(0.01, 12, 600); vals = [g(t) for t in ts]
        roots_t = [brentq(g, ts[k], ts[k+1]) for k in range(len(ts)-1) if vals[k]*vals[k+1] < 0]
        for t in roots_t[:2]:
            r = mixing(table(*BASES[base][0], sides_to_edges(1 + t*(hu - 1)), w), table(*BASES[base][1], sides_to_edges(1 + t*(hd - 1)), w))
            say(f"  one-scale fit [{base}|{rd}]: t = {t:.3f} (max|eta| {t*max(np.abs(hu-1).max(), np.abs(hd-1).max()):.3f}) -> |V_cb| {r['Vcb']:.4f}, |V_ub| {r['Vub']:.5f}, J {r['J']:+.1e};"
                f" m_u/m_t {r['su'][0]**2/r['su'][2]**2:.1e} m_d/m_b {r['sd'][0]**2/r['sd'][2]**2:.1e} Q_d {koideQ(r['sd']):.4f}")
        if not roots_t: say(f"  one-scale fit [{base}|{rd}]: no t in (0, 12) gives |V_us| = 0.225 (max {max(vals)+0.225:.3f})")
json.dump(EX, open('exact.json', 'w'), indent=1)
open('extra_output.txt', 'w').write("\n".join(out) + "\n")
