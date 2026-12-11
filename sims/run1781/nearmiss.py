"""Run 1781: (1) the best near miss (rule i, S3 mf, quark fits, real hop) against kappa; (2) the pure frames-a-day pattern
against run 1780's exact solutions, with its chance level; (3) the z -> 1 limit law check for all sources."""
import json, sys
from stack import *
from mixlib import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
hs = hub_signs(); order, Wi, m, f = tick_data(hs)
say("(1) rule i, S3 mean-free, quark fits / Koide, real and modulus hop, against kappa:")
for kap in (0.0, 0.2, 0.4, 0.5, 0.6, 2/3, 0.7, 0.8, 1.0, 1.5, 2.0, np.pi):
    z = np.exp(1j*kap); at1 = kap == 0.0
    c = solve(operator('i', Wi, m, f, z), src_vec('S3', True), at_one=at1); up, dn, _, _ = sides(c)
    line = []
    for base in BASES:
        for rd in ('C real hop', 'B modulus hop'):
            r, hu, hd = ckm(up, dn, rd, base)
            line.append(f"{base[:5]}/{rd[0]} ({r['Vus']:.3f},{r['Vcb']:.4f},{r['Vub']:.4f}) J{r['J']:+.1e} s{score(r):.2f}")
    say(f"  kappa={kap:.3f}: " + "; ".join(line))
SOLS = json.load(open('<local-path>'))['results']['quark fits, real side amounts, hop weighting']
say("\n(2) the pattern 'amount linear in the side root's frames a day' (hub order: F_u = (1,0,-1), F_d = (3,2,1); mean-free -F, the same"
    " for up and down) against the five exact solutions of run 1780:")
Fu = np.array([1, 0, -1.]); Fd = np.array([3, 2, 1.])
for lam in (1.0, 0.65, 1.5):
    v = np.concatenate([-(Fu - Fu.mean()), -lam*(Fd - Fd.mean())])
    cs = [float(v @ np.array(s['eta_u'] + s['eta_d'])/np.linalg.norm(v)/np.linalg.norm(s['eta_u'] + s['eta_d'])) for s in SOLS]
    say(f"  down/up ratio {lam}: cosines {np.round(cs, 3)}")
# chance: random direction in 4 dims with cos > c with a fixed direction: P = int_c^1 sqrt(1-x^2) dx / (pi/2)
from scipy.integrate import quad
for cc in (0.9, 0.948, 0.95):
    p = quad(lambda x: np.sqrt(1 - x*x), cc, 1)[0]/(np.pi/2)
    say(f"  chance that a random direction in the 4-dim space has cosine > {cc} with one fixed direction: {p:.4f}; with any of 3 distinct: ~{3*p:.3f}")
say("\n(3) z -> 1 limit law: Re c_z -> c0 + const + mu f, mu = (4/3) (sum of f over the source) / (sum of f^2 over the 240 = 1800):")
fv = f.astype(float)
for key in SOURCES:
    s = src_vec(key, True); c0 = solve(operator('iia', Wi, m, f, 1.0), s, at_one=True).real
    c = solve(operator('iia', Wi, m, f, np.exp(1e-5j)), s)
    mu = np.linalg.lstsq(fv[:, None], c.real - c0 - np.mean(c.real - c0), rcond=None)[0][0]
    sf = sum(f[idx[v]] for v in SOURCES[key])
    say(f"  {key}: sum of f over the source = {sf}; mu fitted {mu:+.7f}, law {(4/3)*sf/1800:+.7f}; Im c * kappa = {np.mean(c.imag)*1e-5:+.6f}, law -mean(f c0)/(1.25) = {-np.mean(fv*c0)/1.25:+.6f}")
open('nearmiss_output.txt', 'w').write("\n".join(out) + "\n")
