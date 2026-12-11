"""Run 1781 part B/C: mixing from the stack's steady amounts; z scan; kappa = 2/3; the pattern test; leptons. numpy."""
import json, sys
sys.path.insert(0, '<local-path>')
from stack import *
from mixlib import *
import numlib, mpmath as mp
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
# check mixlib against run 1780's numlib
zt = [1.1, 0.95+0.05j, 0.9]
r1 = mixing(table(*QU, zt), table(*QD, [1, 1, 1.05]))
r2, _ = numlib.mixing(numlib.table(*numlib.QU, [mp.mpc(x) for x in zt]), numlib.table(*numlib.QD, [1, 1, mp.mpf('1.05')]))
say("check mixlib vs numlib:", abs(r1['Vus']-float(r2['Vus'])), abs(r1['Vcb']-float(r2['Vcb'])), abs(r1['J']-float(r2['J'])))

hs = hub_signs(); order, Wi, m, f = tick_data(hs)
SOLS = json.load(open('<local-path>'))['results']['quark fits, real side amounts, hop weighting']
TARGETS = [np.array(s['eta_u'] + s['eta_d']) for s in SOLS[:4]]   # the fifth is a relabelling of the third
TARGETS = [s for i, s in enumerate(TARGETS)]
def pattern_cos(au, ad, rd):
    hu, _ = reading(au, rd); hd, _ = reading(ad, rd)
    v = np.concatenate([np.real(hu) - 1, np.real(hd) - 1]); nv = np.linalg.norm(v)
    if nv < 1e-12: return 0.0
    return max(float(v @ t/(nv*np.linalg.norm(t))) for t in TARGETS)

def amounts(rule, key, mf, z, Wi=Wi, m=m, f=f):
    at1 = abs(z - 1) < 1e-12
    c = solve(operator(rule, Wi, m, f, z), src_vec(key, mf), at_one=at1)
    up, dn, upo, dno = sides(c); return up, dn, upo, dno, c

KAPPA = 2/3; zk = np.exp(1j*KAPPA)
say("\n=== HEADLINE (declared before): rule iia, S3, mean-free, reading A, kappa = 2/3 ===")
up, dn, upo, dno, c = amounts('iia', 'S3', True, zk)
say("  up sides (12),(13),(23):", np.round(up, 5), "  opposite:", np.round(upo, 5))
say("  down sides           :", np.round(dn, 5), "  opposite:", np.round(dno, 5))
for base in BASES:
    for rd in READINGS:
        r, hu, hd = ckm(up, dn, rd, base)
        say(f"  [{base:10s}|{rd:15s}] |V_us| {r['Vus']:.4f} |V_cb| {r['Vcb']:.4f} |V_ub| {r['Vub']:.5f} J {r['J']:+.2e} score {score(r):.2f}"
            f"  eta_u {np.round(hu-1,4)} eta_d {np.round(hd-1,4)}  m_u/m_t {r['su'][0]**2/r['su'][2]**2:.2e} m_d/m_b {r['sd'][0]**2/r['sd'][2]**2:.2e}"
            f" Q_u {koideQ(r['su']):.4f} Q_d {koideQ(r['sd']):.4f} pattern-cos {pattern_cos(up, dn, rd):+.3f}")
# guide row and unperturbed
for base in BASES:
    r = mixing(table(*BASES[base][0], [1, 1, 1]), table(*BASES[base][1], [1, 1, 1]))
    say(f"  unperturbed [{base}]: m_u/m_t {r['su'][0]**2/r['su'][2]**2:.2e}, m_c/m_t {r['su'][1]**2/r['su'][2]**2:.2e}; m_d/m_b {r['sd'][0]**2/r['sd'][2]**2:.2e}, m_s/m_b {r['sd'][1]**2/r['sd'][2]**2:.2e}")

say("\n=== LOOK-ELSEWHERE at kappa = 2/3: 4 rules x 6 sources x raw/mean-free x 5 readings x 2 bases ===")
rows = []
for rule in ('iia', 'iib', 'i', 'iii'):
    for key in ('S3', 'S4', 'Su', 'Sd', 'Se', 'Snu'):
        for mf in (True, False):
            up, dn, upo, dno, c = amounts(rule, key, mf, zk)
            for base in BASES:
                for rd in READINGS:
                    r, hu, hd = ckm(up, dn, rd, base)
                    rows.append(dict(rule=rule, key=key, mf=mf, base=base, rd=rd, Vus=r['Vus'], Vcb=r['Vcb'], Vub=r['Vub'], J=r['J'],
                                     score=score(r), spread=max(np.max(np.abs(hu-1)), np.max(np.abs(hd-1))),
                                     cos=pattern_cos(up, dn, rd), mu=r['su'][0]**2/r['su'][2]**2, md=r['sd'][0]**2/r['sd'][2]**2))
rows.sort(key=lambda x: x['score'])
say(f"  {len(rows)} evaluations; scores: best {rows[0]['score']:.2f}, median {rows[len(rows)//2]['score']:.2f}")
within2 = [x for x in rows if all(abs(np.log(x[k]/G[k])) < np.log(2) for k in ('Vus', 'Vcb', 'Vub'))]
say(f"  within a factor two on all three: {len(within2)}")
for x in rows[:12]:
    say(f"   {x['rule']:3s} {x['key']:3s} {'mf ' if x['mf'] else 'raw'} {x['base']:10s} {x['rd']:15s}: ({x['Vus']:.4f}, {x['Vcb']:.4f}, {x['Vub']:.5f}) J {x['J']:+.1e}"
        f" score {x['score']:.2f} max|eta| {x['spread']:.3f} m_u/m_t {x['mu']:.1e} m_d/m_b {x['md']:.1e}")
for x in within2:
    say("   within 2:", x)
cs = sorted([x['cos'] for x in rows if 'hop' in x['rd'] and x['base'] == 'quark fits'], reverse=True)
say(f"  pattern test (quark fits, hop readings, {len(cs)} candidate patterns x 4 solutions, max over solutions):"
    f" best {cs[0]:.3f}, above 0.9: {sum(1 for c in cs if c > 0.9)}, above 0.95: {sum(1 for c in cs if c > 0.95)};"
    f" chance per comparison above 0.9 = 0.019, so expected above 0.9 among {len(cs)*4} comparisons ~ {0.019*len(cs)*4:.1f}")
spreads = sorted(x['spread'] for x in rows if x['rd'] == 'B modulus hop' and x['base'] == 'Koide both')
say(f"  size of the side amounts (max |eta|, modulus reading) over rules x sources x raw/mf: min {spreads[0]:.3f}, median {spreads[len(spreads)//2]:.3f}, max {spreads[-1]:.3f}")
json.dump(rows, open('mix_kappa.json', 'w'), indent=0, default=float)

say("\n=== z scan: headline rule and source, all readings, Koide both and quark fits ===")
scan = {}
for Nn in (2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 90, 120, 240):
    z = np.exp(2j*np.pi/Nn)
    for rule in ('iia', 'iib'):
        up, dn, upo, dno, c = amounts(rule, 'S3', True, z)
        line = []
        for base in BASES:
            for rd in ('A complex hop', 'B modulus hop', 'C real hop'):
                r, hu, hd = ckm(up, dn, rd, base)
                line.append(f"{base[:5]}/{rd[0]}: ({r['Vus']:.3f},{r['Vcb']:.3f},{r['Vub']:.4f}) s{score(r):.1f}")
                scan[f"{Nn}|{rule}|{base}|{rd}"] = [r['Vus'], r['Vcb'], r['Vub'], r['J'], score(r)]
        say(f"  N={Nn:3d} {rule}: spread up {rel_spread(up):.3f} dn {rel_spread(dn):.3f} | " + "; ".join(line))
json.dump(scan, open('mix_scan.json', 'w'), indent=0)

say("\n=== leptons at kappa = 2/3 (e on the down roots, nu on the up roots), headline rule and source ===")
up, dn, upo, dno, c = amounts('iia', 'S3', True, zk)
for rd in READINGS:
    hu, w = reading(up, rd); hd, _ = reading(dn, rd)
    r = pmns(table(*KOIDE, sides_to_edges(hd), w), table(*NU, sides_to_edges(hu), w))
    r0 = pmns(table(*KOIDE, [1, 1, 1], w), table(*NU, [1, 1, 1], w))
    say(f"  [{rd}] sin^2 12 {r['s12']:.4f} 23 {r['s23']:.4f} 13 {r['s13']:.5f} (guide 0.31, 0.55, 0.022); electron Koide Q {koideQ(r['se']):.5f}"
        f" (unperturbed {koideQ(r0['se']):.5f}); m_e/m_tau {r['se'][0]**2/r['se'][2]**2:.3e} (was {r0['se'][0]**2/r0['se'][2]**2:.3e})")
open('mix_output.txt', 'w').write("\n".join(out) + "\n")
