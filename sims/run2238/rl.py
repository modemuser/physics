"""Run 2238, part B: a Runge-Lenz operator on the net, applied to the machine's 1s, 2s, 2p_z.

A = (p x L - L x p)/(2M) - alpha r/|r|   (Pauli's quantum form; M = 1, alpha = g/pi = 1/a_B, the 1/r tail of g K),
built from the net's own difference operators: D_i with symbol i sin q_i prod_{j != i} cos q_j, i.e.
(D_i f)(x) = 1/8 sum over the eight hops e of e_i f(x + e) (a derivative on the body-centred net), p = -i D,
L = -i l, l = r x D with each product symmetrised (x D + D x)/2. In real form
  A_z = 1/2 (-D_x l_y + D_y l_x + l_x D_y - l_y D_x) - alpha z/r .
On a shell of energy E: K = A / p0, p0 = sqrt(-2ME); in hydrogen L^2 + K^2 = n^2 - 1 and K_z|2s> = +-|2p_z>, K|1s> = 0.
Usage: rl.py aB [sampled]   (full periodic box L = 256 built from the octant by the mirrors)
"""
import sys, os, math, json, resource
sys.dont_write_bytecode = True
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fock import load, cont_sample

def unfold(d, f):
    L = int(d["L"]); h = L // 2; par = str(d["par"])
    axes = [np.arange(0, h + 1) if p == 'e' else np.arange(1, h) for p in par]
    G = np.zeros(tuple(len(a) for a in axes))
    ix = [np.asarray(c) - (0 if p == 'e' else 1) for c, p in zip((d["x"], d["y"], d["z"]), par)]
    G[ix[0], ix[1], ix[2]] = f
    for ax, p in enumerate(par):
        G = np.moveaxis(G, ax, 0)
        if p == 'e':
            G = np.concatenate([G, G[-2:0:-1]], 0)
        else:
            z = np.zeros((1,) + G.shape[1:])
            G = np.concatenate([z, G, z, -G[::-1]], 0)
        G = np.moveaxis(G, 0, ax)
    return G

aB = float(sys.argv[1]); SAMPLED = len(sys.argv) > 2 and sys.argv[2] == "sampled"
de, do = load(aB, 'eee'), load(aB, 'eeo')
L = int(de["L"])
def state(d, i, name):
    f = cont_sample(name, d, aB, i) if SAMPLED else d["vec"][:, i] / np.sqrt(d["w"])
    return unfold(d, f)
psi = {'1s': state(de, 0, '1s'), '2s': state(de, 1, '2s'), '2pz': state(do, 0, '2pz')}
for k, v in psi.items():
    psi[k] = v / math.sqrt(np.sum(v * v))
E = {'1s': -1 / (2 * aB ** 2), '2s': -1 / (8 * aB ** 2), '2pz': -1 / (8 * aB ** 2)} if SAMPLED else \
    {'1s': float(de["E"][0]), '2s': float(de["E"][1]), '2pz': float(do["E"][0])}

q = 2 * np.pi * np.fft.fftfreq(L); qh = 2 * np.pi * np.fft.rfftfreq(L)
cx, cy, cz = np.cos(q)[:, None, None], np.cos(q)[None, :, None], np.cos(qh)[None, None, :]
sx, sy, sz = np.sin(q)[:, None, None], np.sin(q)[None, :, None], np.sin(qh)[None, None, :]
SYM = [sx * cy * cz, cx * sy * cz, cx * cy * sz]
del cx, cy, cz, sx, sy, sz
def D(i, f):
    return np.fft.irfftn(1j * SYM[i] * np.fft.rfftn(f), s=f.shape, axes=(0, 1, 2))
c = np.where(np.arange(L) <= L // 2, np.arange(L), np.arange(L) - L).astype(float)
X, Y, Z = c[:, None, None], c[None, :, None], c[None, None, :]
R = np.sqrt(X ** 2 + Y ** 2 + Z ** 2); zr = np.where(R > 0, Z / np.where(R > 0, R, 1), 0.0); del R
def sym(a, i, f):            # (a D_i + D_i a)/2 f
    return 0.5 * (a * D(i, f) + D(i, a * f))
def l_x(f): return sym(Y, 2, f) - sym(Z, 1, f)
def l_y(f): return sym(Z, 0, f) - sym(X, 2, f)
def A_z(f):
    alpha = 1 / aB
    t = -D(0, l_y(f)) + D(1, l_x(f)) + l_x(D(1, f)) - l_y(D(0, f))
    return 0.5 * t - alpha * zr * f

out = dict(aB=aB, L=L, sampled=SAMPLED, E=E)
Az = {k: A_z(v) for k, v in psi.items()}
ip = lambda a, b: float(np.sum(a * b))
p0_2c = 1 / (2 * aB); p0_2n = math.sqrt(-2 * 0.5 * (E['2s'] + E['2pz']))
p0_1c = 1 / aB; p0_1n = math.sqrt(-2 * E['1s'])
r = {}
r['<2pz|A|2s>/p0c'] = ip(psi['2pz'], Az['2s']) / p0_2c
r['<2s|A|2pz>/p0c'] = ip(psi['2s'], Az['2pz']) / p0_2c
r['<2pz|A|2s>/p0net'] = ip(psi['2pz'], Az['2s']) / p0_2n
r['||K 2s||^2 (p0c)'] = ip(Az['2s'], Az['2s']) / p0_2c ** 2
r['||K 2pz||^2 (p0c)'] = ip(Az['2pz'], Az['2pz']) / p0_2c ** 2
r['share of K 2s in 2pz'] = ip(psi['2pz'], Az['2s']) ** 2 / ip(Az['2s'], Az['2s'])
r['share of K 2pz in 2s'] = ip(psi['2s'], Az['2pz']) ** 2 / ip(Az['2pz'], Az['2pz'])
r['||K 1s||^2 (p0c)'] = ip(Az['1s'], Az['1s']) / p0_1c ** 2
r['||K 1s||^2 (p0net)'] = ip(Az['1s'], Az['1s']) / p0_1n ** 2
r['<1s|A|2pz>/p0_2c'] = ip(psi['1s'], Az['2pz']) / p0_2c
r['maxRSS_GB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e9
out['results'] = r
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f"rl_a{aB:g}{'_sampled' if SAMPLED else ''}.json"), "w"), indent=1)
print(f"a_B={aB:g} sampled={SAMPLED}")
for k, v in r.items():
    print(f"   {k:28s} {v:+.5f}")
