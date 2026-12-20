"""run2209: the chart's numbers by region after one scale s on E_micro(beta_min) (linear, outside nucleus.py's no-loss rule)."""
import sys, os, math, io, contextlib, numpy as np
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "holodeck"))
with contextlib.redirect_stdout(io.StringIO()):
    from physics.tests.nuclei import test_chart as T, nucleus as nu
z = np.load(os.path.join(HERE, "chart.npz")); ks = [tuple(k) for k in z["keys"]]; b2 = z["b2"]; i0 = int(np.argmin(np.abs(b2)))
C = 41.0 / (0.018 * 100 ** (1 / 3))
E = C * z["dE"] + z["eld"]; im = np.argmin(E, 1); emic = E[np.arange(len(ks)), im]; bmin = b2[im]
y = np.array([T.M[k] for k in ks]); F = np.array([nu.binding(*k) for k in ks]); res = y - F
A = np.array([k[0] + k[1] for k in ks])
def five(Z, N):
    AA = Z + N; return [AA, -AA ** (2 / 3), -Z * (Z - 1) / AA ** (1 / 3), -(N - Z) ** 2 / AA, 1 / math.sqrt(AA)]
X5 = np.array([five(*k) for k in ks])
d5 = y - X5 @ np.linalg.lstsq(X5, y, rcond=None)[0]
X6 = np.column_stack([X5, -emic]); d6 = y - X6 @ np.linalg.lstsq(X6, y, rcond=None)[0]
s = np.dot(-emic, res) / np.dot(emic, emic); d1 = res + s * emic
sel = {"all": A > 0, "A < 100": A < 100, "100-149": (A >= 100) & (A < 150), "150-190": (A >= 150) & (A <= 190),
       "191-208": (A > 190) & (A <= 208), "A > 208": A > 208, "N or Z = 50": np.array([50 in k for k in ks]),
       "N or Z = 82": np.array([82 in k for k in ks]), "N = 126": np.array([k[1] == 126 for k in ks])}
print(f"c_hw unit; formula + s(-E_micro), s = {s:.3f}; even-even, Z, N >= 8; mean |miss| (mean signed), measured less calculated")
print(f"{'region':12s} {'n':>4s} | {'formula':>14s} {'+ s E_micro':>14s} | {'five':>14s} {'five + E_micro':>14s} | deformed share")
for nm, m in sel.items():
    f = lambda d: f"{np.mean(np.abs(d[m])):5.2f} ({np.mean(d[m]):+5.2f})"
    print(f"{nm:12s} {m.sum():4d} | {f(res):>14s} {f(d1):>14s} | {f(d5):>14s} {f(d6):>14s} | {np.mean(np.abs(bmin[m]) >= 0.1) * 100:4.0f}%")
for nm, k in (("Sn-100", (50, 50)), ("Sn-132", (50, 82)), ("Pb-208", (82, 126)), ("Er-166", (68, 98)), ("U-238", (92, 146)), ("Ca-40", (20, 20)), ("O-16", (8, 8))):
    if k in ks:
        i = ks.index(k); print(f"   {nm}: b2_min {bmin[i]:+.2f}, E_micro {emic[i]:+.2f} MeV, formula residual {res[i]:+.2f}")
