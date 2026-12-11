"""Run 226c Step 1b: complex link waves with an incoherent reservoir. What is the settled state around a sink?
Free Grover coin outside matter, damped coin alpha(V - inc) in matter (absorbs 1 - alpha^2 of the scattered intensity).
Reservoir nodes (|x| > R) emit fresh random-phase amplitudes on every link each tick and absorb what arrives (no reflection).
Read-out: time-averaged intensity I(x) = sum_d |inc_d|^2, and its deficit vs radius; walkers predict 1/r (diffusive),
ballistic transport predicts 1/r^2. Usage: c_ballistic.py NAME R a alpha steps avg_from"""
import sys, json, time, os
import numpy as np
from lattice import Geometry
from mc import RES, live_update
OPP = [1, 0, 3, 2, 5, 4]; SHIFT = [(0, 1), (0, -1), (1, 1), (1, -1), (2, 1), (2, -1)]
name, R, a, alpha, steps, T0 = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
geo = Geometry(R, a); n = geo.n; shape = (n, n, n)
inside = geo.inside.reshape(shape); matter = geo.matter.reshape(shape); res = ~inside
al = np.where(matter, alpha, 1.0)
rng = np.random.default_rng(3)
inc = np.zeros((6,) + shape, complex)
acc = np.zeros(shape); nacc = 0; absorbed = 0.0; inflow = 0.0
t0 = time.perf_counter(); hist = []
for step in range(steps):
    V = inc.sum(0) / 3
    out = al * (V - inc[OPP])
    if step >= T0:
        absorbed += float(((1 - al ** 2) * (np.abs(V - inc[OPP]) ** 2).sum(0))[matter].sum())
    # reservoir: absorb incoming, emit random phases with |amp|^2 = 1/2 per link (intensity per node = 3 far away)
    nres = int(res.sum())
    for d in range(6):
        out[d][res] = np.sqrt(0.5) * np.exp(2j * np.pi * rng.random(nres))
    for d, (ax, s) in enumerate(SHIFT):
        inc[d] = np.roll(out[d], s, axis=ax)
    if step >= T0:
        acc += (np.abs(inc) ** 2).sum(0); nacc += 1
    if step % 200 == 0:
        hist.append((step, float((np.abs(inc[:, inside]) ** 2).sum(0).mean())))
I = acc / max(nacc, 1)
rr = geo.r.reshape(shape); Rr = np.rint(rr).astype(int)
ok = inside & ~matter
prof = [(r, float(I[ok & (Rr == r)].mean()), int((ok & (Rr == r)).sum())) for r in range(int(a) + 1, R + 1) if (ok & (Rr == r)).any()]
rs = np.array([p[0] for p in prof], float); Is = np.array([p[1] for p in prof])
I_far = 3.0
deficit = I_far - Is
sel = (rs >= a + 2) & (rs <= R - 3) & (deficit > 0)
slope = np.polyfit(np.log(rs[sel]), np.log(deficit[sel]), 1)[0] if sel.sum() >= 3 else float('nan')
out = dict(name=name, R=R, a=a, alpha=alpha, steps=steps, nacc=nacc, minutes=(time.perf_counter() - t0) / 60,
           profile=prof, deficit_slope=float(slope), absorbed_per_tick=absorbed / max(nacc, 1), hist=hist)
json.dump(out, open(os.path.join(RES, f'c_{name}.json'), 'w'), indent=1)
live_update('226c:' + name, dict(step=steps, total=steps, deficit_slope=float(slope)))
print(f'{name}: {out["minutes"]:.2f} min; absorbed per tick {out["absorbed_per_tick"]:.3f}; deficit log-slope {slope:.3f} over r={a+2:.0f}..{R-3}')
for r, Ival, c in prof[::max(1, len(prof) // 10)]:
    print(f'  r={r:2d} I={Ival:.5f} deficit={I_far-Ival:+.5f}  deficit*r={(I_far-Ival)*r:+.4f}  deficit*r^2={(I_far-Ival)*r*r:+.4f}')
print('  intensity mean over time:', [(t, round(v, 4)) for t, v in hist[::max(1, len(hist) // 6)]])
