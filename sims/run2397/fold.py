import itertools, math
import numpy as np
from physics import config
from physics.machine.tick import DAY
from physics.nuclei import few_body as F
from physics.nuclei import seesaws as S
from physics.nuclei import spin_isospin
from physics.nuclei import sweep as W
rng = np.random.default_rng(2397)
MC2 = 938.92; kappa = MC2 / DAY; inv = 39.39; s = 0.2398; w = kappa / inv
X3 = spin_isospin.ground_pull(3, 1)[0]; x4 = W.pull(s, X3) / inv
light = F.light_per_unit(float(config.get("alpha_em")), MC2 / kappa) * kappa
# F1: the cross pull from the slots: two units on 8 distinct slots, each with its own best relations
slots = S.all_slots(); best_rel = sorted(spin_isospin.ground_pull(4, 2)[1])
units = [c for c in itertools.combinations(slots, 4) if sorted(len(a & b) for a, b in itertools.combinations(c, 2)) == best_rel]
cbest = max(np.mean([4.5 - 6 * len(a & b) for a in u1 for b in u2]) for u1 in units for u2 in units if not set(u1) & set(u2))
cworst = min(np.mean([4.5 - 6 * len(a & b) for a in u1 for b in u2]) for u1 in units for u2 in units if not set(u1) & set(u2))
print(f"F1 units with the best inner relations: {len(units)}; cross pull per touching pair, mean over the 16 cross pairs: best {cbest:.3f} w, worst {cworst:.3f} w")
E, v = F.ground(4, x4, 16); P = v ** 2; P /= P.sum()
pts = np.array(F.ball(16)); states = np.array(list(itertools.combinations(range(len(pts)), 3)))
print(f"helium-4 at x = {x4:.4f}: B = {E * kappa:.3f} MeV (gain only), {len(states)} states")
def sample(n):
    k = rng.choice(len(P), size=n, p=P)
    c = np.concatenate([np.zeros((n, 1, 3), int), pts[states[k]]], axis=1)
    return c
M = 4000
T = [t for t in itertools.product(range(-7, 8), repeat=3) if sum(t) % 2 == 0 and 0 < sum(q * q for q in t) <= 48]
rows = []
for t in T:
    a, b = sample(M), sample(M) + np.array(t)
    d2 = ((a[:, :, None, :] - b[:, None, :, :]) ** 2).sum(-1)
    ok = ~(d2 == 0).any(axis=(1, 2))
    touch = (d2 == 2).sum(axis=(1, 2))
    pa = np.argsort(rng.random((M, 4)), axis=1)[:, :2]; pb = np.argsort(rng.random((M, 4)), axis=1)[:, :2]
    rr = np.sqrt(np.take_along_axis(np.take_along_axis(d2, pa[:, :, None], 1), pb[:, None, :], 2).astype(float))
    lt = (1 / np.where(rr == 0, np.inf, rr)).sum(axis=(1, 2))
    rc = np.linalg.norm(a.mean(1) - b.mean(1), axis=1)
    rows.append((rc[ok], touch[ok], lt[ok], ok.mean()))
rc = np.concatenate([r[0] for r in rows]); tc = np.concatenate([r[1] for r in rows]); lt = np.concatenate([r[2] for r in rows])
print("centre distance (u) | samples | touching cross pairs | pull MeV | light MeV | total MeV")
edges = np.arange(0, 9.5, 0.5); best = (0, None)
for lo, hi in zip(edges, edges[1:]):
    m = (rc >= lo) & (rc < hi)
    if m.sum() < 200: continue
    pull = -w * cbest * tc[m].mean(); li = light * lt[m].mean(); tot = pull + li
    print(f"  {lo:4.1f}-{hi:4.1f}  {m.sum():7d}  {tc[m].mean():6.3f}  {pull:8.3f}  {li:6.3f}  {tot:8.3f}")
    if tot < best[0]: best = (tot, (lo, hi))
print(f"F2 frozen bond (best slots): {-best[0]:.3f} MeV at centres {best[1]} u;  cluster counting 2.42 (C-12), 2.41 (O-16); chart_pair 5.28")
accs = np.array([r[3] for r in rows]); print(f"F3 hard-core acceptance over shifts: min {accs.min():.3f}, median {np.median(accs):.3f}")
