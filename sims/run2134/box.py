"""run2134 part 1b: a box of light from the light machine. Inside: the scattering walk (Grover coin, m = 0);
at the places just outside: the same family at m = pi/2 (coin -1, 'everything bounces', BOD-015 at D = pi).
Eigenstates of the closed net; link stress, the meetings' stress as the virial of the bounce forces, von Laue.
Usage: python box.py R1 R2 ...   (3D ball radii in cube sides; 1D box always run). Writes box_<tag>.json, box.out."""
import json, sys, time
import numpy as np
import scipy.sparse as sps
sys.dont_write_bytecode = True
import walklib as W

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
def prog(stage, frac):
    try: P = json.load(open("progress.json"))
    except Exception: P = {"started": time.time(), "stages": {}}
    P["stages"][stage] = frac; P["now"] = time.time(); json.dump(P, open("progress.json", "w"))
    import dash; dash.write()


def build(places_in, links, ulen):
    """places_in: list of integer tuples inside; links: integer link vectors (n x dim), rev(j) = j + n/2 mod n.
    ulen: length of one link in the units of the positions' integer coordinates. Returns operators and bookkeeping."""
    n = len(links); half = n // 2
    rev = lambda j: (j + half) % n
    inside = set(places_in)
    wall = set()
    for x in inside:
        for s in links:
            y = tuple(np.add(x, s))
            if y not in inside: wall.add(y)
    places = sorted(inside) + sorted(wall)
    pid = {x: i for i, x in enumerate(places)}
    # basis: (place, j) with the link x + s_j present
    basis = []
    for x in places:
        for j, s in enumerate(links):
            if tuple(np.add(x, s)) in pid: basis.append((x, j))
    bid = {b: i for i, b in enumerate(basis)}
    N = len(basis)
    G = 2 * np.ones((n, n)) / n - np.eye(n)            # Grover on n links
    C = sps.lil_matrix((N, N)); P = sps.lil_matrix((N, N))
    for x in places:
        js = [j for j in range(n) if (x, j) in bid]
        idx = [bid[(x, j)] for j in js]
        if x in inside:
            for a, ia in zip(js, idx):
                for b, ib in zip(js, idx): C[ia, ib] = G[a, b]
        else:
            for ia in idx: C[ia, ia] = -1.0
        for j, ia in zip(js, idx):                       # out along s_j arrives at x + s_j, labelled rev(j)
            y = tuple(np.add(x, links[j])); P[bid[(y, rev(j))], ia] = 1.0
    C = C.tocsr(); P = P.tocsr()
    U = P @ C
    shat = np.array(links, float) / np.linalg.norm(np.array(links[0], float))
    pos = np.array([b[0] for b in basis], float) / ulen   # place of each basis state, in link lengths
    jj = np.array([b[1] for b in basis])
    iswall = np.array([b[0] in wall for b in basis])
    return dict(U=U, C=C, N=N, shat=shat, pos=pos, j=jj, iswall=iswall, n_in=len(inside), n_wall=len(wall), dim=len(links[0]))


def measure(B, psi):
    C, shat, pos, jj = B["C"], B["shat"], B["pos"], B["j"]
    out = C @ psi
    t_out = np.abs(out) ** 2; t_in = np.abs(psi) ** 2
    # link stress per unit energy: each chi crosses one link a tick (E12: links null, unit speed)
    TL = np.einsum('k,ka,kb->ab', t_out, shat[jj], shat[jj])
    # force at each meeting: outgoing momentum minus incoming; incoming on label j travelled along -s_j
    Fk = (t_out[:, None] + t_in[:, None]) * shat[jj]
    TM = np.einsum('ka,kb->ab', pos, Fk)
    TMw = np.einsum('ka,kb->ab', pos[B["iswall"]], Fk[B["iswall"]])
    wall_time = float(t_out[B["iswall"]].sum())       # share of chi leaving a wall place this tick
    return TL, TM, TMw, wall_time


def eigen(B, nwant=40):
    U = B["U"].toarray()
    lam, V = np.linalg.eig(U)
    om = -np.angle(lam)
    moving = np.where((np.abs(np.sin(om)) > 1e-7))[0]
    order = moving[np.argsort(np.abs(om[moving]))]
    return om, V, order


def report(tag, B, om, V, order, R):
    res = dict(tag=tag, R=R, N=B["N"], n_in=B["n_in"], n_wall=B["n_wall"], n_flat=int(len(om) - len(order)), states=[])
    # positive frequencies, the lowest few multiplets
    pos_order = [i for i in order if om[i] > 0]
    ws = np.array([om[i] for i in pos_order])
    # group multiplets
    groups = []; cur = [pos_order[0]]
    for a, b in zip(pos_order[:-1], pos_order[1:]):
        if abs(om[b] - om[a]) < 1e-8: cur.append(b)
        else: groups.append(cur); cur = [b]
    groups.append(cur)
    say(f"[{tag}] R = {R}: dim {B['N']}, places inside {B['n_in']}, wall places {B['n_wall']}, flat (omega = 0, pi) states {res['n_flat']}")
    for g in groups[:4]:
        TLs = []; TMs = []; TMws = []; wt = []
        for i in g:
            psi = V[:, i] / np.linalg.norm(V[:, i])
            TL, TM, TMw, w = measure(B, psi)
            TLs.append(TL); TMs.append(TM); TMws.append(TMw); wt.append(w)
        TL = np.mean(TLs, 0); TM = np.mean(TMs, 0); TMw = np.mean(TMws, 0)
        d = B["dim"]
        ev = np.linalg.eigvalsh((TL + TL.T) / 2)
        laue = float(np.abs(TL + (TM + TM.T) / 2).max())
        laue_single = float(max(np.abs(a + b).max() for a, b in zip(TLs, TMs)))
        row = dict(omega=float(om[g[0]]), mult=len(g), omega_R=float(om[g[0]] * R) if R else None, TL=TL.tolist(), TL_eig=ev.tolist(),
                   trace_E12=float(-1 + np.trace(TL)), TM=TM.tolist(), TM_wall=TMw.tolist(), vonLaue_mult=laue, vonLaue_single=laue_single,
                   wall_share=float(np.mean(wt)))
        res["states"].append(row)
        say(f"   omega = {om[g[0]]:.5f} (x{len(g)}){'' if not R else f', omega R = {om[g[0]]*R:.4f}'} | link stress per energy, eigenvalues {np.round(ev, 4)} (radiation 1/3 each in 3D)"
            f" | trace (E12 form) {-1+np.trace(TL):.1e} | meetings' stress (virial) diag {np.round(np.diag(TM), 4)}, of it at the walls {np.round(np.diag(TMw), 4)}"
            f" | T_L + T_M max {laue:.1e} (single states {laue_single:.1e}) | share of chi leaving a wall place {np.mean(wt):.4f}")
    return res


if __name__ == "__main__":
    t0 = time.time()
    ALL = {}
    # ---- 1D: (i) two links on one line, places 0..L-1 inside (coin X = Grover on 2: pass), walls at -1 and L
    for L in (10, 40):
        B = build([(x,) for x in range(L)], [(1,), (-1,)], 1.0)
        om, V, order = eigen(B)
        ALL[f"1D_L{L}"] = report(f"(i) 1D L={L}", B, om, V, order, L)
    prog("box 1D", 1.0)
    # ---- 3D: (iii) eight links, BCC places in half-cube coordinates (all coordinates of one parity)
    links = [tuple(int(2 * c) for c in s) for s in W.S8V]
    radii = [float(a) for a in sys.argv[1:]] or [2.0]
    for k, R in enumerate(radii):
        r2 = int(np.ceil(2 * R))
        pts = []
        for x in range(-r2, r2 + 1):
            for y in range(-r2, r2 + 1):
                for z in range(-r2, r2 + 1):
                    if (x - y) % 2 == 0 and (y - z) % 2 == 0 and (x * x + y * y + z * z) <= (2 * R) ** 2:
                        pts.append((x, y, z))
        tb = time.time()
        B = build(pts, links, np.sqrt(3))    # a link is sqrt3 half-cube units long
        tb2 = time.time()
        om, V, order = eigen(B)
        te = time.time()
        ALL[f"3D_R{R}"] = report(f"(iii) 3D ball R={R}", B, om, V, order, R)
        say(f"   timing: build {tb2-tb:.1f} s, dense eig of dim {B['N']} {te-tb2:.1f} s")
        prog("box 3D", (k + 1) / len(radii))
    tag = "_".join(str(r) for r in radii)
    json.dump(ALL, open(f"box_{tag}.json", "w"), indent=1)
    open(f"box_{tag}.out", "w").write("\n".join(OUT) + "\n")
    say(f"total {time.time()-t0:.1f} s")
