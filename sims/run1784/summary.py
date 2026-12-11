"""Run 1784: all candidates together: hits, best by chi2 under W and P, the shape against the needed table. Output summary_output.txt."""
import json, glob, numpy as np
R = json.load(open('spectral.json'))
for f in sorted(glob.glob('box_K*.json')): R += json.load(open(f))
R = [r for r in R if 'skip' not in r]
out = []
def say(s): print(s); out.append(s)
say(f"candidates scored: {len(R)} (C1 {sum(r['cat']=='C1' for r in R)}, C2 {sum(r['cat']=='C2' for r in R)}, C3 {sum(r['cat']=='C3' for r in R)})")
for m in ('W', 'P'):
    say(f"hits under {m}: {sum(r[m]['hit'] for r in R)}")
    for r in sorted(R, key=lambda r: r[m]['chi2'])[:8]:
        x = r[m]; say(f"   {x['chi2']:9.1f} max {x['maxres']:6.2f} |V| {x['Vus']:.4f} {x['Vcb']:.4f} {x['Vub']:.5f} J {x['J']:.2e} d {x['delta']:.2f} | {r['name']}")
    for cat in ('C1', 'C2', 'C3'):
        rr = sorted([r for r in R if r['cat'] == cat], key=lambda r: r[m]['chi2'])
        say(f"   {cat}: best {rr[0][m]['chi2']:.1f}, median {np.median([r[m]['chi2'] for r in rr]):.0f}")
# shape: up triangle phi(-1), phi(0)=1, phi(1); second difference (fold) and odd part; down sides phi(1..3) where one function of F
NEED = {-1: 0.998, 0: 1, 1: 0.973, 2: 0.988, 3: 1.038}; NEEDARG = {-1: 0.025, 0: 0, 1: 0.022, 2: 0.026, 3: 0.049}
say("\nshape on the up triangle (relative to the root at rest): |phi(-1)|, |phi(1)|, fold = |phi(1)| + |phi(-1)| - 2, odd = |phi(1)| - |phi(-1)|, max |arg|;"
    " needed (run 1783 median): 0.998, 0.973, fold -0.029, odd -0.025, |arg| 0.02-0.05")
for r in sorted(R, key=lambda r: r['W']['chi2']):
    u = [complex(*z) for z in r['rel_up']]; d = [complex(*z) for z in r['rel_dn']]
    pm1, p1 = abs(u[2]), abs(u[0])
    say(f"   {pm1:7.4f} {p1:7.4f} fold {p1 + pm1 - 2:+.4f} odd {p1 - pm1:+.4f} | down F=3,2,1: {abs(d[0]):.4f} {abs(d[1]):.4f} {abs(d[2]):.4f}"
        f" | max|arg| {max(abs(np.angle(z)) for z in u + d):.3f} | F-consistent {r['F_consistency']:.3g} | {r['name']}")
open('summary_output.txt', 'w').write("\n".join(out) + "\n")
