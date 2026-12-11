"""Run 1785: score c0 = (i/sqrt12) e^{-i pi/30} and its neighbours with run 1784's scorer (masses held, both tolerance sets)."""
import sys, math, cmath, itertools
sys.path.insert(0, '../run1784'); sys.path.insert(0, '../run1783')
from lib84 import *
mods = {'1/sqrt12': 1/math.sqrt(12), '2/7': 2/7, '0.29': 0.29, '1/4': 0.25, 'tan(2/9)': math.tan(2/9), '2/9': 2/9, '3/10': 0.3, 'sqrt(1/12)*cos(pi/30)': math.cos(math.pi/30)/math.sqrt(12), '1/(2 sqrt3) + 0': 0.288675, '7/24': 7/24, '0.2873(fit)': abs(complex(0.03022, 0.28733))}
angs = {'pi/30': math.pi/30, '1/10': 0.1, '1/9': 1/9, '2pi/30': 2*math.pi/30, 'pi/24': math.pi/24, 'pi/36': math.pi/36, 'pi/32': math.pi/32, 'pi/28': math.pi/28, '0': 0.0, '2/9/2': 1/9, '0.10479(fit)': math.atan2(0.03022, 0.28733)}
rows = []
for (mn, m), (an, a) in itertools.product(mods.items(), angs.items()):
    c = 1j*m*cmath.exp(-1j*a)
    W, P = both(1 + c*F_U, 1 + c*F_D)
    rows.append((P['chi2'], mn, an, c, W['chi2'], W['maxres'], P['maxres'], P['delta']))
rows.sort(key=lambda r: r[0])
out = [f"{len(rows)} slopes c = i m e^(-i a); P = review's errors, W = wide; hit = max|res| < 2"]
for r in rows[:25] + [x for x in rows if x[1] == '1/sqrt12' and x[2] == 'pi/30']:
    out.append(f"m = {r[1]:>22} a = {r[2]:>13}  c = {r[3].real:+.6f}{r[3].imag:+.6f}i  P chi2 {r[0]:9.2f} max {r[6]:6.2f} delta {r[7]:.4f} | W chi2 {r[4]:8.2f} max {r[5]:5.2f}")
out.append(f"hits under P: {sum(r[6] < 2 for r in rows)} of {len(rows)}; under W: {sum(r[5] < 2 for r in rows)}")
c0 = 1j/math.sqrt(12)*cmath.exp(-1j*math.pi/30)
W, P = both(1 + c0*F_U, 1 + c0*F_D)
out.append("c0 in full, P: " + str({k: (round(v, 6) if isinstance(v, float) else v) for k, v in P.items() if k in ('chi2', 'maxres', 'delta')}))
for k in ('V', 'J', 'res', 'ratios', 'Vus', 'Vcb', 'Vub'):
    if k in P: out.append(f"  {k}: {P[k]}")
out.append("  keys: " + ", ".join(P.keys()))
print("\n".join(out)); open('check_output.txt', 'w').write("\n".join(out) + "\n")
