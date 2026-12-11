# T5c: the ring's own cycle D_L (Floquet period L ticks) and the thirty-tick day D_30 = D_L^(30/L), one hand at m = 0 and
# both hands with the mass: dimension of the zero set (points, lines or surfaces) from the scaling of the small-phase share,
# and the lowest phase away from the origin with the mass on.
import sys, json, numpy as np
sys.path.insert(0, '<local-path>')
from ringsetup import *
def Fb(a, k, G):   # batch F_a
    c = np.cos(k/2)[:, None, None]; s = np.sin(k/2)[:, None, None]
    return c*np.eye(4)[None] - s*np.asarray(G[a])[None]
def Uhb(K, G):
    A = Fb(2, K[:, 2], G) @ Fb(1, K[:, 1], G) @ Fb(0, K[:, 0], G)
    B = Fb(0, K[:, 0], G) @ Fb(1, K[:, 1], G) @ Fb(2, K[:, 2], G)
    M = len(K); D = np.zeros((M, 8, 8)); D[:, :4, :4] = A; D[:, 4:, 4:] = B
    return Rev[None] @ D @ S8[None]
K0 = np.array([[0.3, -1.2, 2.2]]); assert np.abs(Uhb(K0, Lq)[0] - Uh(K0[0], Lq)).max() < 1e-13
def cycle(ri, K, m, hands='both', lag=True):
    gs = [int(GAIN[i]) for i in rings[ri]]; M = len(K)
    if hands == 'L':
        D = np.broadcast_to(np.eye(8), (M, 8, 8)).copy()
        for g in gs: D = Uhb(g*K, Lq) @ D
        return D, gs
    D = np.broadcast_to(np.eye(16, dtype=complex), (M, 16, 16)).copy(); Mmat = Mm(m)
    for g in gs:
        UR = Uhb(g*K, Rq); UR = (S8[None] @ UR @ S8[None]) if lag else UR
        W = np.zeros((M, 16, 16), complex); W[:, :8, :8] = Uhb(g*K, Lq); W[:, 8:, 8:] = UR
        D = (Mmat[None] @ W) @ D
    return D, gs
if __name__ == '__main__':
    rng = np.random.default_rng(11)
    N = 12000
    K = rng.uniform(0, 4*np.pi, (N, 3))
    eps = np.array([0.005, 0.01, 0.02, 0.04])
    out = {}
    for ri in range(23):
        DL, gs = cycle(ri, K, 0.0, hands='L'); L_ = len(gs)
        p_cyc = np.min(np.abs(np.angle(np.linalg.eigvals(DL))), axis=1)
        D30 = np.linalg.matrix_power(DL, 30//L_)
        p_day = np.min(np.abs(np.angle(np.linalg.eigvals(D30))), axis=1)
        sh_c = [float(np.mean(p_cyc < e)) for e in eps]; sh_d = [float(np.mean(p_day < e)) for e in eps]
        # exponent of the share against eps: 1 surfaces, 2 lines, 3 points
        def expo(sh):
            sh = np.array(sh); ok = sh > 0
            return float(np.polyfit(np.log(eps[ok]), np.log(sh[ok]), 1)[0]) if ok.sum() >= 2 else float('nan')
        # with the mass: own cycle, m = 0.01: lowest |omega| among points away from the origin class (|k mod 4pi FCC| > 0.3)
        m = 0.01
        Dm, _ = cycle(ri, K[:4000], m)
        pm = np.min(np.abs(np.angle(np.linalg.eigvals(Dm))), axis=1)
        rest = L_*m
        out[ri] = dict(L=L_, f=int(sum(gs)), share_cycle=sh_c, expo_cycle=expo(sh_c), share_day=sh_d, expo_day=expo(sh_d),
                       massive_cycle_min=float(pm.min()), massive_cycle_share_below_rest=float(np.mean(pm < 0.999*rest)), rest=rest)
        print(f"ring {ri:2d} L={L_:2d} f={sum(gs):3d} | m=0 one hand: share<eps cycle {np.round(sh_c,4)} expo {expo(sh_c):.2f}; day {np.round(sh_d,4)} expo {expo(sh_d):.2f} | m=0.01 both hands, own cycle: min|w| {pm.min():.5f} vs rest L m = {rest:.3f}; share below rest {np.mean(pm < 0.999*rest):.4f}")
    json.dump(out, open('<local-path>', 'w'), indent=1)
