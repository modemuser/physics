"""Run 1781: all 256 orders of the nine mirrors, kappa = 2/3, source S3 mean-free, four rules, five readings, two bases."""
import json, sys
from stack import *
from mixlib import *
sys.path.insert(0, '<local-path>')
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
SOLS = json.load(open('<local-path>'))['results']['quark fits, real side amounts, hop weighting']
TARGETS = [np.array(s['eta_u'] + s['eta_d']) for s in SOLS[:4]]
def pcos(hu, hd):
    v = np.concatenate([np.real(hu) - 1, np.real(hd) - 1]); nv = np.linalg.norm(v)
    return 0.0 if nv < 1e-12 else max(float(v @ t/(nv*np.linalg.norm(t))) for t in TARGETS)
z = np.exp(2j/3); s = src_vec('S3', True)
rows = []
for k, sg in enumerate(ALL_SIGNS):
    order, Wi, m, f = tick_data(sg)
    for rule in ('iia', 'iib', 'i', 'iii'):
        c = solve(operator(rule, Wi, m, f, z), s)
        up, dn, upo, dno = sides(c)
        for base in BASES:
            for rd in READINGS:
                r, hu, hd = ckm(up, dn, rd, base)
                rows.append(dict(k=k, rule=rule, base=base, rd=rd, Vus=r['Vus'], Vcb=r['Vcb'], Vub=r['Vub'], J=r['J'], score=score(r),
                                 eta=float(max(np.abs(hu - 1).max(), np.abs(hd - 1).max())), cos=pcos(hu, hd),
                                 Fu=[int(f[idx[x]]) for x in UP_ROOTS], Fd=[int(f[idx[x]]) for x in DN_ROOTS],
                                 mu=float(r['su'][0]**2/r['su'][2]**2), md=float(r['sd'][0]**2/r['sd'][2]**2)))
    if k % 32 == 0: say("order", k, "done")
json.dump(rows, open('orders.json', 'w'), default=float)
for rule in ('iia', 'iib', 'i', 'iii'):
    R_ = [x for x in rows if x['rule'] == rule]
    sc = sorted(x['score'] for x in R_); et = sorted(x['eta'] for x in R_ if x['rd'] == 'B modulus hop' and x['base'] == 'Koide both')
    w2 = [x for x in R_ if all(abs(np.log(x[q]/G[q])) < np.log(2) for q in ('Vus', 'Vcb', 'Vub'))]
    cs = sorted([x['cos'] for x in R_ if x['base'] == 'quark fits' and 'hop' in x['rd']], reverse=True)
    say(f"rule {rule}: {len(R_)} evaluations; score best {sc[0]:.2f}, median {sc[len(sc)//2]:.2f}; within a factor two on all three: {len(w2)};"
        f" side size max|eta| (modulus) min {et[0]:.3f} median {et[len(et)//2]:.3f} max {et[-1]:.3f};"
        f" pattern cos best {cs[0]:.3f}, >0.9: {sum(c > 0.9 for c in cs)} of {len(cs)} (x4 solutions; chance ~{0.019*4*len(cs):.0f})")
    for x in sorted(w2, key=lambda x: x['score'])[:6]:
        say(f"    order {x['k']:3d} {x['base']:10s} {x['rd']:15s} ({x['Vus']:.4f}, {x['Vcb']:.4f}, {x['Vub']:.5f}) J {x['J']:+.1e} score {x['score']:.2f}"
            f" max|eta| {x['eta']:.3f} Fu {x['Fu']} Fd {x['Fd']} m_u/m_t {x['mu']:.1e} m_d/m_b {x['md']:.1e}")
allw2 = [x for x in rows if all(abs(np.log(x[q]/G[q])) < np.log(2) for q in ('Vus', 'Vcb', 'Vub'))]
say(f"ALL: {len(rows)} evaluations, within a factor two on all three: {len(allw2)} ({len(allw2)/len(rows):.3%});"
    f" also J within a factor three of 3e-5 (sign right): {sum(1 for x in allw2 if 1e-5 < x['J'] < 9e-5)}")
open('orders_output.txt', 'w').write("\n".join(out) + "\n")
