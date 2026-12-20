import json, math
import numpy as np
from physics import config
from physics.machine.tick import DAY
from physics.nuclei import few_body as F
from physics.nuclei import sweep as W
MC2 = 938.92; kappa = MC2 / DAY
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * kappa
c = W.Curves.from_rows(json.load(open("sims/run2393/curves.json"))["curves"])
obs = {"d": 2.2246, "t": 8.482, "He-3": 7.718, "He-4": 28.296}
sig = {"d": 0.01 * 2.2246, "t": 0.01 * 8.482, "He-3": 0.03 * 7.718, "He-4": 0.01 * 28.296}
chi = lambda s, inv: W.chi2(W.nuclei(c, 1 / inv, s, kappa, light), obs, sig)
# T1: the spline against a direct solve at points off the grid
for A, x in ((2, 0.9131), (3, 0.7653), (4, 0.7653)):
    R2 = {2: 400, 3: 50, 4: 16}[A]
    print(f"T1 A={A} x={x}: spline {float(c.gain[A](x)):.6f} direct {F.gain(A, x, R2):.6f}", flush=True)
S = np.linspace(0.20, 0.30, 401); I = np.linspace(38, 41, 1201)
G = np.array([[chi(s, i) for i in I] for s in S])
k = np.unravel_index(G.argmin(), G.shape)
print(f"S1 best: s = {S[k[0]]:.4f}, kappa/w = {I[k[1]]:.4f}, chi2 = {G[k]:.3f};  nuclei {W.nuclei(c, 1 / I[k[1]], S[k[0]], kappa, light)}")
inside = G <= 9.49
area = inside.sum() * (S[1] - S[0]) * (I[1] - I[0])
ss, ii = S[inside.any(axis=1)], I[inside.any(axis=0)]
print(f"S2 region: s {ss.min():.4f} to {ss.max():.4f}, kappa/w {ii.min():.4f} to {ii.max():.4f}, area {area:.5f}")
forms = [("4π²", 4 * math.pi ** 2), ("15φ²", 15 * ((1 + 5 ** .5) / 2) ** 2), ("24φ", 24 * (1 + 5 ** .5) / 2), ("25φ", 25 * (1 + 5 ** .5) / 2)]
As, Ai = W.allowed(0.20, 0.30, 12), W.allowed(38, 41, 12, forms)
dens = len(As) * len(Ai) / ((0.30 - 0.20) * (41 - 38))
surv = sorted((chi(sv, iv), sn, iname) for sn, sv in As for iname, iv in Ai if chi(sv, iv) <= 9.49)
print(f"S3 allow-list: {len(As)} s values x {len(Ai)} kappa/w values; chance survivors {area * dens:.2f}; survivors {len(surv)}:")
for x2, sn, iname in surv:
    print(f"   s = {sn:5s} kappa/w = {iname:7s} chi2 = {x2:.2f}")
print(f"S4 s = 1/4: best kappa/w {I[G[np.argmin(abs(S - 0.25))].argmin()]:.4f}, chi2 {G[np.argmin(abs(S - 0.25))].min():.3f}")
