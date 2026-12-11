"""Run 2240 (A), (D) on the machine's own states (run 2238's vectors, a_B = 4, 6, 8, L = 256).
(A) on Fock's sphere with one p0 for 2s and 2p_z:
    - the quarter turn in the (xi_4, xi_z) plane (the generator K_z) applied to the machine's Phi_2s, overlap with Phi_2pz;
      the same turn in the (xi_4, xi_x) plane (K_x) as a control (should give 0 against 2p_z);
    - the machine's parabolic states (2s +- 2p_z in position; the Fourier factor -i on the odd axis restored) against
      the z1|z2 split's z1 = xi_4 + i xi_z and conj z1 (purity);
    - physical means of the two latitudes: xi_4 (time|space) and u_H = |z1|^2 - |z2|^2 (z1|z2), for 2s and 2p_z.
(D) <N> = <p^2>/p0^2 under the atom's probability, p^2 the net's own -Delta_net (symbol 2 lam), exact on the net.
Usage: split_machine.py aB  -> split_machine_a<aB>.json
"""
import sys, os, json, math
sys.dont_write_bytecode = True
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run2238")); sys.path.insert(0, os.path.join(HERE, "..", "run2230"))
import fock as FK
from atomlib import Sector

aB = float(sys.argv[1]); M = 1.0; m = math.pi / 4; g = math.pi / (M * aB)
de, do = FK.load(aB, 'eee'), FK.load(aB, 'eeo')
st = {'1s': (de, 0, 1), '2s': (de, 1, 2), '2pz': (do, 0, 2)}
grids = {k: FK.octgrid(d, i) for k, (d, i, n) in st.items()}
out = dict(aB=aB)

def inv_stereo(X, p0):
    return p0 * X[:, :3] / (1 + X[:, 3])[:, None]

def sphere_fn(name, Pts, p0):
    A, axes, par = grids[name]
    ph = FK.phi_at(A, axes, par, Pts)
    return ph * (p0 ** 2 + np.sum(Pts ** 2, 1)) ** 2

for tag, p0 in (("cont", 1 / (2 * aB)), ("best_common", 1.025 / (2 * aB))):
    Q, W = FK.quad(p0)
    X = FK.xi(Q, p0); den = p0 ** 2 + np.sum(Q ** 2, 1); dO = W * (2 * p0 / den) ** 3
    Ph = {k: sphere_fn(k, Q, p0) for k in ('2s', '2pz')}
    phys = {k: Ph[k] / den ** 2 for k in Ph}                       # phi itself
    rec = {}
    # fit to the four coordinates (flat measure)
    basis = [X[:, 3], X[:, 0], X[:, 1], X[:, 2]]
    G = np.array([[np.sum(dO * a * b) for b in basis] for a in basis])
    co = {}
    for k in Ph:
        c = np.linalg.solve(G, np.array([np.sum(dO * a * Ph[k]) for a in basis]))
        nrm = math.sqrt(np.sum(W * phys[k] ** 2))
        co[k] = c / nrm
        rec[f"coef_{k}"] = [float(t) for t in co[k]]
        rec[f"share_{k}"] = float(c @ G @ c / np.sum(dO * Ph[k] ** 2))
    # parabolic purity: Phi_2s ~ a4 xi4, Phi_2p(true) = -i * cz xi_z
    a4 = co['2s'][0]; cz = co['2pz'][3]
    for s in (+1, -1):
        # (2s + s 2p_z)/sqrt2 -> a4 xi4 - i s cz xi_z ; components on z1 = xi4 + i xiz and conj z1 (equal norms on S^3)
        cz1 = (a4 - s * cz) / 2; cbar = (a4 + s * cz) / 2
        rec[f"parabolic_{'+' if s > 0 else '-'}_purity"] = float(max(cz1 ** 2, cbar ** 2) / (cz1 ** 2 + cbar ** 2))
    # quarter turns: Phi_2s(R xi), R in the (xi4, xi_z) plane (K_z) and (xi4, xi_x) plane (K_x)
    for nm, ax in (("Kz", 2), ("Kx", 0)):
        for sgn in (+1, -1):
            Xr = X.copy(); Xr[:, 3] = sgn * X[:, ax]; Xr[:, ax] = -sgn * X[:, 3]
            ok = Xr[:, 3] > -0.999
            Pr = inv_stereo(Xr[ok], p0)
            ok2 = np.sum(Pr ** 2, 1) < FK.PMAX ** 2
            idx = np.nonzero(ok)[0][ok2]
            F = sphere_fn('2s', Pr[ok2], p0)
            num = np.sum(dO[idx] * Ph['2pz'][idx] * F)
            n1 = math.sqrt(np.sum(dO * Ph['2pz'] ** 2)); n2 = math.sqrt(np.sum(dO * Ph['2s'] ** 2))
            rec[f"{nm}{'+' if sgn > 0 else '-'}_overlap_2pz_with_turned_2s"] = float(num / (n1 * n2))
            rec[f"{nm}_flat_weight_kept"] = float(np.sum(dO[idx]) / np.sum(dO))
    # physical means of the two latitudes
    uH = X[:, 3] ** 2 + X[:, 2] ** 2 - X[:, 0] ** 2 - X[:, 1] ** 2
    for k in phys:
        w = W * phys[k] ** 2
        rec[f"mean_xi4_{k}"] = float(np.sum(w * X[:, 3]) / np.sum(w))
        rec[f"mean_uH_{k}"] = float(np.sum(w * uH) / np.sum(w))
        rec[f"mean_N_ball_{k}"] = float(np.sum(w * np.sum(Q ** 2, 1)) / np.sum(w) / p0 ** 2)
    out[tag] = rec
    print(tag, json.dumps({k: (round(v, 5) if isinstance(v, float) else [round(t, 5) for t in v]) for k, v in rec.items()}), flush=True)

# (D) <p^2> on the net, exact: <f, -Delta_net f> = <f, 2 lam f>
dres = {}
for par, d in (('eee', de), ('eeo', do)):
    S = Sector(256, g, m, par, keep_lam=True)
    for i in range(d["vec"].shape[1]):
        v = d["vec"][:, i]
        name = {('eee', 0): '1s', ('eee', 1): '2s', ('eeo', 0): '2pz'}.get((par, i))
        if name is None: continue
        n = st[name][2]
        p2 = float(v @ S.apply_symbol(2 * S.lam, v) / (v @ v))
        E = float(d["E"][i]); p0n = math.sqrt(-2 * M * E); p0c = 1 / (n * aB)
        T = float(v @ S.apply_symbol(S.T, v) / (v @ v)); Vm = float(v @ (S.V * v) / (v @ v))
        dres[name] = dict(p2=p2, N_cont=p2 / p0c ** 2, N_net=p2 / p0n ** 2, T=T, V=Vm, E=E,
                          virial_2T_over_minusV=2 * T / (-Vm), minusT_over_E=-T / E)
        print(name, json.dumps({k: round(x, 5) for k, x in dres[name].items()}), flush=True)
    del S
out["D"] = dres
json.dump(out, open(os.path.join(HERE, f"split_machine_a{aB:g}.json"), "w"), indent=1)
