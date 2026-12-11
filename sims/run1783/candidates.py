"""Run 1783 part B: every parameter-free candidate for the side amounts, tested with each quark sector's (A, delta) free
(the four mass ratios held exactly through (S, R), then all eight residuals polished over the four numbers).
Categories: L linear h = 1 + cF with structural c (both signs); R return-law amounts; E even functions (with phases);
Q quarter-type; S the stack's own steady counts at kappa = 2/3 (run 1781's four rules, six sources, raw and mean-free, three
readings), taken as the amounts themselves. A hit: all eight residuals within 2 tolerances.
The electron: phi(F_d) on its own form (sqrt2, 2/9), p = 1 (the root at rest carries amount 1) and p from Koide's Q.
Output candidates_output.txt, candidates.json."""
import sys, json, numpy as np, multiprocessing as mp
sys.path.insert(0, '<local-path>')
from lib83 import *
K = KAPPA
FS = np.array([-1, 0, 1, 2, 3.])
def fromF(fun):
    """a function of F -> (phi on up edges, phi on down edges, phi(0))."""
    return np.array([fun(x) for x in F_U], complex), np.array([fun(x) for x in F_D], complex), complex(fun(0.0))
C = []          # (category, name, phi_u edges, phi_d edges, norm, post_hoc)
def addF(cat, nm, fun, post=False):
    pu, pd, n0 = fromF(fun); C.append((cat, nm, pu, pd, n0, post))
# ---- L: linear, structural slopes, both signs (conjugates equivalent)
LIN = {'i/4': 0.25j, 'i 2/9': 2j/9, 'i/6': 1j/6, 'i/(2pi)': 1j/(2*np.pi), 'i kappa/2 = i/3': 1j*K/2, 'i/(2 sqrt3)': 1j/(2*np.sqrt(3)),
       'i/(2 sqrt2)': 1j/(2*np.sqrt(2)), 'i sin(2/9)': 1j*np.sin(2/9), 'i tan(2/9)': 1j*np.tan(2/9), 'i sin(kappa/2)': 1j*np.sin(K/2),
       'i tan(kappa/3)': 1j*np.tan(K/3), 'i 2pi/30': 2j*np.pi/30, 'e^{i kappa/3} - 1': np.exp(1j*K/3) - 1, 'e^{i kappa} - 1': np.exp(1j*K) - 1,
       '(e^{i kappa} - 1)/2': (np.exp(1j*K) - 1)/2, 'e^{2 pi i/30} - 1': np.exp(2j*np.pi/30) - 1, '(e^{i kappa} - 1)/kappa/... = (e^{ik}-1)/(3k)': (np.exp(1j*K) - 1)/(3*K),
       'i e^{i 2/9}/4': 1j*np.exp(2j/9)/4, 'i e^{-i 2/9}/4': 1j*np.exp(-2j/9)/4, 'i e^{i kappa}/4': 1j*np.exp(1j*K)/4, 'i e^{-i kappa}/4': 1j*np.exp(-1j*K)/4,
       'i/9 (1 - 4 alpha omega at 1/3)': 1j/9, 'i/8': 0.125j, 'i/2': 0.5j, '1/4 (real)': 0.25, 'tanh-ish i kappa/(1+i kappa) /2': 1j*K/(1 + 1j*K)/2}
for nm, c in LIN.items():
    addF('L', f"1 + cF, c = {nm} = {c:.4f}", lambda F, c=c: 1 + c*F)
    addF('L', f"1 - cF, c = {nm}", lambda F, c=c: 1 - c*F)
# ---- R: return law (CRY-835) as amounts
for kn, kk in (('kappa=2/3', K), ('2pi/30', 2*np.pi/30), ('2pi/3', 2*np.pi/3)):
    addF('R', f"e^(i {kn} F) [pure linear phase]", lambda F, kk=kk: np.exp(1j*kk*F))
    addF('R', f"(1 + e^(i {kn} F))/2", lambda F, kk=kk: (1 + np.exp(1j*kk*F))/2)
    for rho in (1/2, 2/3, 1/3):
        addF('R', f"(1-rho)/(1 - rho e^(i {kn} F)), rho = {rho:.3f}", lambda F, kk=kk, rho=rho: (1 - rho)/(1 - rho*np.exp(1j*kk*F)))
# the return law per root: ring length r = 30/gcd(30, f), f/gcd frames on; and the mean of z^{-n} over one ring of ticks
import math
from stack import *
hs = hub_signs(); order, Wi, m, f = tick_data(hs)
def ring_frames(r):
    i = idx[r]; j = i; fr = [0]
    while True:
        fr.append(fr[-1] + m[j]); j = Wi[j]
        if j == i: break
    return np.array(fr[:-1]), fr[-1]
RU = [ring_frames(r) for r in UP_ROOTS]; RD = [ring_frames(r) for r in DN_ROOTS]      # sides order (12),(13),(23)
def per_root(fun):
    pu = sides_to_edges([fun(*x) for x in RU]); pd = sides_to_edges([fun(*x) for x in RD])
    return np.array(pu, complex), np.array(pd, complex), complex(fun(*RU[1]))
for kn, kk in (('kappa=2/3', K), ('2pi/30', 2*np.pi/30)):
    for sg in (1, -1):
        pu, pd, n0 = per_root(lambda fr, net, kk=kk, sg=sg: np.mean(np.exp(-1j*sg*kk*fr)))
        C.append(('R', f"mean over one ring of e^(-+i {kn} n), sign {sg:+d}", pu, pd, n0, False))
    for rho in (1/2, 2/3, 1/3):
        pu, pd, n0 = per_root(lambda fr, net, kk=kk, rho=rho: (1 - rho)/(1 - rho*np.exp(1j*kk*net)))
        C.append(('R', f"per return: (1-rho)/(1 - rho e^(i {kn} (frames on))), rho = {rho:.3f}", pu, pd, n0, False))
    pu, pd, n0 = per_root(lambda fr, net, kk=kk: np.exp(1j*kk*len(fr)/30))
    C.append(('R', f"e^(i {kn} ring/30)", pu, pd, n0, False))
pu, pd, n0 = per_root(lambda fr, net: len(fr)/30.0)
C.append(('R', "ring length/30 (real)", pu, pd, n0, False))
# ---- E: even functions, times phases
MODS = {'1 + F^2/16': lambda F: 1 + F*F/16, 'sqrt(1 + F^2/16)': lambda F: np.sqrt(1 + F*F/16), '1 + (kappa F)^2/4': lambda F: 1 + (K*F)**2/4,
        '1 + (kappa F)^2/8': lambda F: 1 + (K*F)**2/8, 'cos(kappa F/2)': lambda F: np.cos(K*F/2), '1/cos(kappa F/2)': lambda F: 1/np.cos(K*F/2),
        'cos(2 pi F/30)': lambda F: np.cos(2*np.pi*F/30), '1/(1 + F^2/16)': lambda F: 1/(1 + F*F/16), '1 + F^2/12': lambda F: 1 + F*F/12,
        'exp(F^2/16)': lambda F: np.exp(F*F/16), '1 + (2/9) F^2/... = 1 + 2F^2/81': lambda F: 1 + 2*F*F/81}
PHS = {'0': lambda F: 0.0, 'arctan(F/4)': lambda F: np.arctan(F/4), 'arctan(kappa F/2)': lambda F: np.arctan(K*F/2),
       'arctan(2F/9)': lambda F: np.arctan(2*F/9), '(kappa F)^2/8 (even phase)': lambda F: (K*F)**2/8}
for mn, mf in MODS.items():
    for pn, pf in PHS.items():
        addF('E', f"|phi| = {mn}, arg = {pn}", lambda F, mf=mf, pf=pf: mf(F)*np.exp(1j*pf(F)))
# ---- Q: quarter-type
addF('Q', "Grover coin on 8 links: 1 + (i/4) F (= L i/4)", lambda F: 1 + 0.25j*F)
addF('Q', "Grover: (1 - i/4)^(-F)  [geometric]", lambda F: (1 - 0.25j)**(-F))
addF('Q', "(1 + i/4)^F  [geometric]", lambda F: (1 + 0.25j)**F)
addF('Q', "e^{(i/4) F} (pure phase)", lambda F: np.exp(0.25j*F))
addF('Q', "(1 + i F/4)/(1 - i F/4) (pure phase, non-linear)", lambda F: (1 + 0.25j*F)/(1 - 0.25j*F))
addF('Q', "1 + i F/4 + (i F/4)^2/2 (2nd order of e^{iF/4})", lambda F: 1 + 0.25j*F + (0.25j*F)**2/2)
addF('Q', "1 + 4 alpha omega i F/4 at (1/3,2/3) = 1 + 2iF/9", lambda F: 1 + 2j*F/9)
# ---- S: the stack's own steady counts at kappa = 2/3 (run 1781), amounts themselves
z = np.exp(1j*K)
for rule in ('iia', 'iib', 'i', 'iii'):
    L = operator(rule, Wi, m, f, z)
    for key in ('S3', 'S4', 'Su', 'Sd', 'Se', 'Snu'):
        for mfree in (True, False):
            c = solve(L, src_vec(key, mfree))
            up, dn, upo, dno = sides(c)
            for rd in ('complex', 'modulus', 'real'):
                g = (lambda a: a) if rd == 'complex' else (np.abs if rd == 'modulus' else np.real)
                pu = np.array(sides_to_edges(g(up)), complex); pd = np.array(sides_to_edges(g(dn)), complex)
                C.append(('S', f"stack rule {rule}, source {key}, {'mean-free' if mfree else 'raw'}, {rd}", pu, pd, complex(g(up)[1]), False))

def run(i):
    cat, nm, pu, pd, n0, post = C[i]
    if np.any(np.abs(pu) < 1e-12) or np.any(np.abs(pd) < 1e-12): return None
    best, _ = eval_shapes(pu, pd, polish=6, want=1); b = best[0]
    su, du, sd, dd = b['x']; r = mix(Mz(zs(su, du, pu)), Mz(zs(sd, dd, pd)))
    e1 = electron(pd/n0, p=1.0) if abs(n0) > 1e-12 else None; e2 = electron(pd)
    ivu = pu/np.mean(pu); ivd = pd/np.mean(pd)
    return dict(cat=cat, name=nm, post=post, chi2=b['chi2'], res=b['res'].tolist(), maxres=float(np.max(np.abs(b['res']))),
                Vus=r['Vus'], Vcb=r['Vcb'], Vub=r['Vub'], J=r['J'], mu=list(ratios(r['mu'])), md=list(ratios(r['md'])),
                bu=b['bu'], bd=b['bd'], A2=[(2*su)**2, (2*sd)**2], delta=[du, dd],
                amounts_up=[[float(x.real), float(x.imag)] for x in edges_to_sides(ivu)], amounts_dn=[[float(x.real), float(x.imag)] for x in edges_to_sides(ivd)],
                e_p1=(None if e1 is None else dict(err=e1['err'], Q=e1['Q'])), e_koide=dict(p=e2['p'], err=e2['err'], evmin=e2['evmin']))
if __name__ == '__main__':
    with mp.Pool(10) as P: R = P.map(run, range(len(C)))
    R = [r for r in R if r is not None]
    out = []
    def say(*a):
        s = " ".join(str(x) for x in a); print(s); out.append(s)
    say(f"candidates evaluated: {len(R)} (L {sum(r['cat']=='L' for r in R)}, R {sum(r['cat']=='R' for r in R)}, E {sum(r['cat']=='E' for r in R)},"
        f" Q {sum(r['cat']=='Q' for r in R)}, S {sum(r['cat']=='S' for r in R)})")
    hits = [r for r in R if r['maxres'] < 2]
    say(f"hits (all eight within 2 tolerances): {len(hits)}")
    for cat in ('L', 'R', 'E', 'Q', 'S'):
        rr = sorted([r for r in R if r['cat'] == cat], key=lambda r: r['chi2'])
        say(f"\n== category {cat}: {len(rr)} candidates; best ten by chi^2 (4 fitted numbers: (A, delta) per sector):")
        for r in rr[:10]:
            ek = r['e_koide']; e1 = r['e_p1']
            say(f"  chi^2 {r['chi2']:9.2f} max|res| {r['maxres']:6.2f} | {r['name']}")
            say(f"      |V| {r['Vus']:.4f} {r['Vcb']:.4f} {r['Vub']:.5f} J {r['J']:+.2e}; branches {r['bu']},{r['bd']}; residuals {np.round(r['res'], 2)}")
            say(f"      amounts/mean up {[complex(round(a,3), round(b,3)) for a, b in r['amounts_up']]} down {[complex(round(a,3), round(b,3)) for a, b in r['amounts_dn']]}")
            say(f"      electron: p = 1 log errors {None if e1 is None else np.round(e1['err'], 3)}; p from Q ({ek['p']:.3f}) log errors {np.round(ek['err'], 3)}")
        say(f"   distribution of chi^2 in {cat}: min {rr[0]['chi2']:.2f}, median {np.median([r['chi2'] for r in rr]):.1f}")
    json.dump(R, open('candidates.json', 'w'), indent=0, default=float)
    open('candidates_output.txt', 'w').write("\n".join(out) + "\n")
