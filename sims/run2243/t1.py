# T1 mass at every node class; T2 chirality at single points; T3 spin of the corner nodes. Uses physics.walk (the project's step).
import sys, itertools, json, numpy as np
sys.path.insert(0, '<local-path>')
from physics.walk import tick, pair_tick, mass_tick, K_swap, L, R
from scipy.linalg import schur
np.set_printoptions(precision=5, suppress=True, linewidth=160)
out = {}
def ph(M): return np.angle(np.linalg.eigvals(M))
# classes at omega=0 in units of pi (CRY-636)
classes = [(0,0,0),(0,0,2),(0,1,1),(0,1,3),(1,0,1),(1,0,3),(1,1,0),(1,1,2)]
# T1: rest quasi-energies of the massive pair at each class, m = 0.1, 0.3
res = {}
for m in (0.1, 0.3):
    for c in classes:
        k = np.pi*np.array(c, float)
        U = pair_tick(k); W = mass_tick(k, m)
        pu = np.sort(np.abs(ph(U))); pw = np.sort(np.abs(ph(W)))
        n0 = int(np.sum(pu < 1e-9)); npi = int(np.sum(np.abs(pu-np.pi) < 1e-9))
        nm = int(np.sum(np.abs(pw-m) < 1e-9)); npm = int(np.sum(np.abs(pw-(np.pi-m)) < 1e-9))
        nmin = float(pw.min())
        res[f"m={m} k/pi={c}"] = dict(U_at_0=n0, U_at_pi=npi, W_at_m=nm, W_at_pi_minus_m=npm, W_min_abs_phase=nmin)
        print(f"m={m} k/pi={c}: U mult at 0 {n0}, at pi {npi} | W mult at m {nm}, at pi-m {npm}, smallest |omega| {nmin:.12f}")
out['T1_rest'] = res
# the +-pi/2 touchings: find one: prod cos k_a = -1, e.g. k=(pi,0,0)
for m in (0.0, 0.3, 1.0):
    k = np.array([np.pi, 0, 0])
    pw = np.sort(ph(mass_tick(k, m)))
    print('k=(pi,0,0) m', m, 'phases of W:', pw)
    # nearby point: dispersion
    q = np.array([1e-3, 2e-3, -1.5e-3])
    pw2 = np.sort(ph(mass_tick(k+q, m)))
    print('   at +q:', pw2, ' |q|/2=', np.linalg.norm(q)/2)
out['T1_halfpi_note'] = 'see stdout'
# a generic-k check of the law cos w = cos m cos phi (CRY-623), 20 random k
rng = np.random.default_rng(1)
mx = 0
for _ in range(20):
    k = rng.uniform(-2*np.pi, 2*np.pi, 3); m = rng.uniform(0, 1)
    cw = np.sort(np.cos(ph(mass_tick(k, m)))); cp = np.sort(np.cos(m)*np.cos(ph(pair_tick(k))))
    mx = max(mx, np.abs(cw-cp).max())
print('law cos w = cos m cos phi, max dev over 20 random k:', mx); out['law_dev'] = mx

# T3: spin / velocity matrices at each class, one hand (V_L), the degenerate group at phase 0
def vel_mats(Vf, k0, w0=0.0, h=1e-6, tol=1e-7):
    V0 = Vf(k0); T, Z = schur(V0, output='complex'); d = np.angle(np.diag(T)*np.exp(-1j*w0))
    P = Z[:, np.abs(d) < tol]
    G = []
    for a in range(3):
        e = np.zeros(3); e[a] = h
        dV = (Vf(k0+e)-Vf(k0-e))/(2*h)
        # V(k0+q) ~ V0 (1 - i q.G) on the group:  G_a = i V0^-1 dV  projected
        Ga = P.conj().T @ (1j*np.linalg.inv(V0) @ dV) @ P
        G.append((Ga+Ga.conj().T)/2)
    return P, G
spin = {}
for c in classes:
    k0 = np.pi*np.array(c, float)
    P, G = vel_mats(lambda k: tick(k, L).astype(complex), k0)
    n = P.shape[1]
    # remove the flat (k-independent) direction? keep all; compute eigen of q.G for random unit q
    evs = []
    for _ in range(5):
        u = rng.normal(size=3); u /= np.linalg.norm(u)
        evs.append(np.sort(np.linalg.eigvalsh(sum(u[a]*G[a] for a in range(3)))))
    Cas = sum(g@g for g in G)
    comm = G[0]@G[1]-G[1]@G[0]
    # check su(2): [G0,G1] = i s G2 with a scale s (allow sign and anisotropic metric by a fit)
    s = np.vdot(1j*G[2], comm).real/np.vdot(G[2], G[2]).real if np.linalg.norm(G[2]) > 0 else 0
    res_comm = np.linalg.norm(comm - 1j*s*G[2])
    chi = np.sign(np.linalg.det(np.array([[np.trace(G[a]@G[b]).real for b in range(3)] for a in range(3)])))
    spin[str(c)] = dict(mult=n, eig_q_dot_G=[list(np.round(e, 6)) for e in evs[:2]], casimir_eigs=list(np.round(np.linalg.eigvalsh(Cas), 6)), comm_scale=s, comm_residual=float(res_comm))
    print(f"class {c}: mult {n}; eig(u.G) {np.round(evs[0],6)}; Casimir eigs {np.round(np.linalg.eigvalsh(Cas),6)}; [G0,G1]=i s G2 with s={s:.6f}, resid {res_comm:.1e}")
out['T3_spin'] = spin
json.dump(out, open('<local-path>', 'w'), indent=1, default=float)
