"""Run 1964, part B: run 1933's atom (a light walker bound to a fixed heavy site by -g K) driven by a classical, uniform
oscillating field on the links, through the walk's own minimal coupling k -> k - A(t) (a phase exp(-+ i A) on every hop by its z part).
   .venv/bin/python sims/run1964/run_b.py states          # levels, states, matrix elements, reduced model  -> states.npz, out_b_states.txt
   .venv/bin/python sims/run1964/run_b.py full <name> <Omega_R> <which: 2p|2s|det> <ticks>
Digits only.  What is added to the walk: the field (classical, one mode, uniform over the atom, amplitude by hand), g and the fixed heavy site (run 1933's)."""
import sys, os, math, json, time, importlib.util
sys.dont_write_bytecode = True
import numpy as np
import scipy.fft as sfft
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.linalg import expm

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("r33", os.path.join(HERE, "..", "run1933", "run.py"))
r33 = importlib.util.module_from_spec(spec); spec.loader.exec_module(r33)
L, aB, m = 64, 4.0, math.pi / 4
g = math.pi / (math.tan(m) * aB)
E1c = -math.tan(m) * (g / math.pi) ** 2 / 2
NS = 18

def grids():
    q = 2 * np.pi * np.fft.fftfreq(L)
    return np.cos(q)[:, None, None] * np.cos(q)[None, :, None], q

def states():
    S = r33.setup(L, g, m)
    M = len(S["V"])
    mv = lambda p: r33.H0(S, p) + S["V"] * p
    rng = np.random.default_rng(1)
    ev, vec = eigsh(LinearOperator((M, M), matvec=mv, dtype=float), k=NS, which="SA", tol=1e-10, ncv=60, maxiter=20000, v0=rng.normal(size=M))
    o = np.argsort(ev); ev, vec = ev[o], vec[:, o]
    cxy, q = grids()
    cz, sz = np.cos(q)[None, None, :], np.sin(q)[None, None, :]
    c = math.cos(m) * cxy * cz
    vz_sym = math.cos(m) * cxy * sz / np.sqrt(1 - c * c)            # d omega / d k_z
    mzz_sym = math.cos(m) * cxy * cz / np.sqrt(1 - c * c) + (math.cos(m) * cxy * sz) ** 2 * c / (1 - c * c) ** 1.5   # d2 omega / d k_z^2
    def apply(sym, psi):
        G = np.zeros((L, L, L), dtype=complex); G[S["xs"], S["ys"], S["zs"]] = psi
        return sfft.ifftn(sym * sfft.fftn(G, workers=4), workers=4)[S["xs"], S["ys"], S["zs"]]
    Vz = np.array([vec.T @ apply(vz_sym, vec[:, j]) for j in range(NS)]).T      # Vz[i, j] = <i| v_z |j>
    Mzz = np.array([vec.T @ apply(mzz_sym, vec[:, j]) for j in range(NS)]).T
    zc = np.where(S["zs"] <= L // 2, S["zs"], S["zs"] - L).astype(float)
    Z = vec.T @ (zc[:, None] * vec)
    par = [float(v @ v[r33.op_index(S, lambda x, y, z: (-x, -y, -z))]) for v in vec.T[:6]]
    np.savez(os.path.join(HERE, "states.npz"), ev=ev, vec=vec, Vz=Vz, Mzz=Mzz, Z=Z, V=S["V"], xs=S["xs"], ys=S["ys"], zs=S["zs"])
    return ev, vec, Vz, Mzz, Z, par

def pick(ev, Vz):
    """indices: 1s = 0; among states 1..4 (the n = 2 shell: A1g + T1u) the bright one b = sum_j M_j |j> / |M|, 2s the one with no M."""
    Mj = Vz[1:5, 0]
    i2s = 1 + int(np.argmin(np.abs(Mj)))
    p = [j for j in range(1, 5) if j != i2s]
    return i2s, p

def reduced(ev, Vz, Mzz, Om, A0, T, dt=1.0, second=True, n0=0):
    c = np.zeros(NS, dtype=complex); c[n0] = 1
    H0 = np.diag(ev).astype(complex); out = np.zeros((T + 1, NS)); out[0] = abs(c) ** 2
    for s in range(T):
        A = A0 * math.sin(Om * (s + 0.5) * dt)
        H = H0 - A * Vz + (0.5 * A * A * Mzz if second else 0)
        c = expm(-1j * H * dt) @ c
        out[s + 1] = abs(c) ** 2
    return out

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "states":
        t0 = time.time()
        ev, vec, Vz, Mzz, Z, par = states()
        P = print
        P(f"box L = {L}, a_B = {aB}, g = {g:.6f}, m = pi/4; continuum ground level E1c = {E1c:.6f}; {time.time()-t0:.0f} s")
        P("levels (E, E/E1c):", [(round(float(e), 6), round(float(e / E1c), 4)) for e in ev[:10]])
        P("parity of the first six:", [round(x, 6) for x in par])
        i2s, p = pick(ev, Vz)
        M = Vz[p, 0]; Mabs = float(np.sqrt((abs(M) ** 2).sum()))
        P(f"2s is state {i2s}: E = {ev[i2s]:.6f}; 2p are states {p}: E = {[round(float(ev[j]),6) for j in p]}")
        w0 = float(np.mean(ev[p]) - ev[0]); w2s = float(ev[i2s] - ev[0])
        P(f"level differences: 2p - 1s = {w0:.6f} = {w0/abs(E1c):.4f} |E1c| = {w0/abs(ev[0]):.4f} of the net's ground level; 2s - 1s = {w2s:.6f}; 2p - 2s = {w0-w2s:.6f}")
        P(f"run 1933 (L = 192): 2p - 1s = 0.038988 = (1.5013 - 0.2537) |E1c| = 1.2476 |E1c| = 0.8310 of its ground level; here/there = {w0/0.038988:.4f}")
        P(f"matrix elements <n=2 | v_z | 1s>: 2p: {np.round(M, 6)}; |M| = {Mabs:.6f}; 2s: {Vz[i2s,0]:.2e}")
        zb = float(np.sqrt((abs(Z[p, 0]) ** 2).sum()))
        P(f"<2p|z|1s> = {zb:.4f} = {zb/aB:.4f} a_B (hydrogen 0.7449 a_B); |M| / (w0 <2p|z|1s>) = {Mabs/(w0*zb):.4f} (1 if v = i[H, z]); <2s|z|1s> = {abs(Z[i2s,0]):.2e}")
        P(f"so the Rabi frequency is Omega_R = A0 |M|, and the selection: the 2s matrix element is {abs(Vz[i2s,0])/Mabs:.1e} of the 2p's")
        # reduced model (18 states): scan of the driving frequency
        OmR = 0.004; A0 = OmR / Mabs; T = 2400
        P(f"\nreduced model, {NS} states, A0 = {A0:.5f} (Omega_R = {OmR}), {T} ticks, with the A^2 term: largest occupation of the 2p shell and of the 2s against the driving frequency")
        best = None
        for x in (0.70, 0.80, 0.90, 0.94, 0.97, 0.98, 0.99, 1.00, 1.01, 1.02, 1.03, 1.06, 1.10, 1.20, 1.30):
            o = reduced(ev, Vz, Mzz, x * w0, A0, T)
            p2 = o[:, p].sum(axis=1); mx = float(p2.max())
            P(f"   Omega/w0 = {x:.2f}: max P(2p) = {mx:.4f}  (two-level formula {1/(1+((x-1)*w0/OmR)**2):.4f}), max P(2s) = {o[:, i2s].max():.2e}, least P(1s) = {o[:,0].min():.4f}, max outside n = 1, 2: {(1 - o[:, [0, i2s] + p].sum(axis=1)).max():.4f}")
            if best is None or mx > best[1]: best = (x, mx)
        P(f"   peak at Omega/w0 = {best[0]:.2f}")
        o = reduced(ev, Vz, Mzz, w0, A0, T); p2 = o[:, p].sum(axis=1)
        tpk = int(np.argmax(p2[: int(1.5 * math.pi / OmR)])); P(f"   at resonance: first maximum of P(2p) = {p2[tpk]:.4f} at tick {tpk}; pi/Omega_R = {math.pi/OmR:.0f}")
        OmR2 = 0.0004; A2 = OmR2 / Mabs; T2 = int(math.pi / OmR2)
        o = reduced(ev, Vz, Mzz, w2s, A2, T2)
        P(f"   weak drive (Omega_R = {OmR2}) at the 1s-2s difference for {T2} ticks: max P(2s) = {o[:, i2s].max():.2e}, max P(2p) = {o[:, p].sum(axis=1).max():.4f} (off resonance by {w0-w2s:.5f}: two-level {1/(1+((w0-w2s)/OmR2)**2):.4f})")
        o = reduced(ev, Vz, Mzz, w0, A2, T2)
        P(f"   the same drive at the 1s-2p difference: max P(2p) = {o[:, p].sum(axis=1).max():.4f}, max P(2s) = {o[:, i2s].max():.2e}")
        json.dump(dict(w0=w0, w2s=w2s, Mabs=Mabs, i2s=i2s, p=p), open(os.path.join(HERE, "states.json"), "w"))
    else:
        name, OmR, which, T = sys.argv[2], float(sys.argv[3]), sys.argv[4], int(sys.argv[5])
        d = np.load(os.path.join(HERE, "states.npz")); J = json.load(open(os.path.join(HERE, "states.json")))
        ev, vec, V, xs, ys, zs = d["ev"], d["vec"], d["V"], d["xs"], d["ys"], d["zs"]
        w0, w2s, Mabs, i2s, p = J["w0"], J["w2s"], J["Mabs"], J["i2s"], J["p"]
        cxy, q = grids(); cm = math.cos(m)
        eV = np.exp(-0.5j * V)
        def step(psi, A):
            G = np.zeros((L, L, L), dtype=complex); G[xs, ys, zs] = eV * psi
            F = sfft.fftn(G, workers=4)
            F *= np.exp(-1j * (np.arccos(np.clip(cm * cxy * np.cos(q - A)[None, None, :], -1, 1)) - m))
            return eV * sfft.ifftn(F, workers=4)[xs, ys, zs]
        # the levels of the split step itself (one tick, V/2 . H0 . V/2): phase of the undriven 1s and 2p over 200 ticks
        def eff(j, n=200):
            psi = vec[:, j].astype(complex); ph = 0.0; prev = 1.0 + 0j
            for _ in range(n):
                psi = step(psi, 0.0); o = np.vdot(vec[:, j], psi); ph += float(np.angle(o / prev)); prev = o
            return -ph / n, float(abs(o) ** 2)
        e1, k1 = eff(0); e2, k2 = eff(p[0]); es, ks = eff(i2s)
        w0s, w2ss = e2 - e1, es - e1
        Om = dict([("2p", w0s), ("2s", w2ss), ("det", w0s - 3 * OmR)])[which]
        A0 = OmR / Mabs
        out = [f"run {name}: Omega_R = {OmR}, A0 = {A0:.5f}, drive '{which}' at Omega = {Om:.6f}, {T} ticks, one split step a tick",
               f"levels of the split step: 1s {e1:.6f} (exact {ev[0]:.6f}, kept {k1:.5f}), 2p {e2:.6f} (exact {ev[p[0]]:.6f}), 2s {es:.6f} (exact {ev[i2s]:.6f}); 2p - 1s = {w0s:.6f} against {w0:.6f} ({(w0s/w0-1)*100:+.2f} per cent); 2s - 1s = {w2ss:.6f}"]
        psi = vec[:, 0].astype(complex); rec = []; t0 = time.time()
        for s in range(T + 1):
            if s % 25 == 0:
                c = vec.T @ psi; pp = abs(c) ** 2
                rec.append((s, float(pp[0]), float(pp[p].sum()), float(pp[i2s]), float(1 - pp.sum()), float(np.vdot(psi, psi).real)))
            psi = step(psi, A0 * math.sin(Om * (s + 0.5)))
        rec = np.array(rec)
        out.append(f"time {time.time()-t0:.0f} s; norm kept to {abs(rec[:,5]-1).max():.1e}")
        im = int(np.argmax(rec[:, 2]))
        out.append(f"max P(2p shell) = {rec[im,2]:.4f} at tick {int(rec[im,0])} (pi/Omega_R = {math.pi/OmR:.0f}); least P(1s) = {rec[:,1].min():.4f}; max P(2s) = {rec[:,3].max():.2e}; max outside the lowest {NS} states = {rec[:,4].max():.4f}")
        out.append("tick  P(1s)  P(2p)  P(2s)  outside-18")
        for r in rec[:: max(1, len(rec) // 24)]: out.append(f"{int(r[0]):6d} {r[1]:.4f} {r[2]:.4f} {r[3]:.2e} {r[4]:.4f}")
        open(os.path.join(HERE, f"out_b_{name}.txt"), "w").write("\n".join(out) + "\n")
        np.save(os.path.join(HERE, f"rec_{name}.npy"), rec)
        print("\n".join(out))
