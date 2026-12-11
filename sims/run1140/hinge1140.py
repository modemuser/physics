"""Run 1140: two bodies past a line where four blocks of differently shaped solids meet (see lab_notes.md)."""
import os, json, math, numpy as np
from scipy.optimize import brentq
B7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1107", "body1107.py"); src = open(B7).read().replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % B7)
exec(src.split("# ---------- A: uniform table")[0]); HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
C = 31.5; WD = 5.0; SMU2 = math.sin(MU) ** 2
def lawv(p, a0):
    """the law for a block with the x-y tilt a0 alone; p a list of three numbers or arrays"""
    Nf = [[math.cos(a0), math.sin(a0), 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]; r = 1.0; q = [0.0, 0.0, 0.0]
    for ax in range(3):
        c0, sv = np.cos(p[ax]), [np.sin(p[ax]) * Nf[ax][i] for i in range(3)]
        r, q = r * c0 - sum(q[i] * sv[i] for i in range(3)), [r * sv[i] + c0 * q[i] + (q[(i + 1) % 3] * sv[(i + 2) % 3] - q[(i + 2) % 3] * sv[(i + 1) % 3]) for i in range(3)]
    return np.arcsin(CD * np.sqrt(SMU2 * r * r + sum(x * x for x in q)))
def vel(p, a0, h=1e-5):
    p = np.array(p, float); return np.array([(lawv(list(p + h * np.eye(3)[i]), a0) - lawv(list(p - h * np.eye(3)[i]), a0)) / (2 * h) for i in range(3)])
def gmat(a0): k = math.sin(a0); return np.linalg.inv(np.array([[1, k], [k, 1.0]]))
def ang_to(v, link, a0):
    g = gmat(a0); v = np.array(v[:2]); l = np.array(link, float); return math.acos((v @ g @ l) / math.sqrt((v @ g @ v) * (l @ g @ l)))
def ucell(a0): return ([Z + a0, Z, Z], [Z + 1.0, Z, Z], Z)
KX, KY, KZ = np.meshgrid(J.KF, J.KF, J.KF, indexing="ij")
def make(p, centre, a0, width=5.0):
    """a packet of the block's own going-forward kind, momentum by momentum"""
    u, _ = A.spinor(p, m, bg); P, M = A.packet(p, centre, width, u); cell = ucell(a0)
    P2, M2 = step(*step(P, M, cell, +1), cell, -1); E2 = 2 * lawv([KX, KY, KZ], a0); den = np.exp(-1j * E2) - np.exp(1j * E2)
    ok = np.abs(den) > 0.3; dens = np.where(ok, den, 1.0)
    f = lambda a, b: np.fft.ifftn(np.where(ok, (np.fft.fftn(b, axes=(1, 2, 3)) - np.exp(1j * E2) * np.fft.fftn(a, axes=(1, 2, 3))) / dens, 0), axes=(1, 2, 3))
    P, M = f(P, P2), f(M, M2)
    P1, M1 = step(P, M, cell, +1); ph1 = -np.angle(np.vdot(P, P1) + np.vdot(M, M1)); P1, M1 = P1 * np.exp(1j * ph1), M1 * np.exp(1j * ph1)
    P = np.where(even, P, P1); M = np.where(even, M, M1); nrm = math.sqrt(float((np.abs(P) ** 2).sum() + (np.abs(M) ** 2).sum())); P, M = P / nrm, M / nrm
    Pb, Mb = step(*step(P, M, cell, sgf), cell, sgf); ov = np.vdot(P, Pb) + np.vdot(M, Mb)
    return P, M, abs(ov), -np.angle(ov) / 2
def run(phi, side, pmag=0.5):
    sx, sy = np.sign(J.GX - C), np.sign(J.GY - C); a_field = -phi * sx * sy; cell = ([a_field, Z, Z], [Z + 1.0, Z, Z], Z)
    a_in = -phi * (-1) * side; a_out = -phi * (+1) * side       # block before (x < c) and after (x > c), on this side in y
    # momentum whose velocity is along +x in the first block
    py = brentq(lambda t: vel([pmag, t, 0.0], a_in)[1], -0.3, 0.3); p_in = [pmag, py, 0.0]; v_in = vel(p_in, a_in); E = float(lawv(p_in, a_in))
    rs = np.random.default_rng(3); smp = np.array(p_in) + rs.standard_normal((300, 3)) / (2 * WD); smp = np.concatenate([smp, 2 * np.array(p_in) - smp]); vi, vo, Es = [], [], []
    for q in smp:
        Eq = float(lawv(list(q), a_in)); 
        try: qx = brentq(lambda t: float(lawv([t, q[1], q[2]], a_out)) - Eq, 0.02, 1.3)
        except ValueError: continue
        vi.append(vel(q, a_in)); vo.append(vel([qx, q[1], q[2]], a_out)); Es.append(Eq)
    v_in = np.mean(vi, 0); v_out = np.mean(vo, 0); E = float(np.mean(Es))
    P, M, pur, Eseen = make(p_in, (C - 16, C + 11 * side, 32), a_in, WD); nsteps = int(round(32 / v_in[0])); pos = []
    for t in range(nsteps + 1):
        d = (np.abs(P) ** 2).sum(0) + (np.abs(M) ** 2).sum(0); d2 = d.sum(2); ix, iy = np.unravel_index(np.argmax(d2), d2.shape); cx, cy = float(ix), float(iy)
        for _ in range(6):
            w = d * ((np.abs(J.GX - cx) < 13) & (np.abs(J.GY - cy) < 13)); cx, cy = float((w * J.GX).sum() / w.sum()), float((w * J.GY).sum() / w.sum())
        pos.append([cx, cy, float((w * J.GZ).sum() / w.sum())]); inside = float(w.sum())
        if t < nsteps: P, M = step(P, M, cell, sgf)
    back = float(d[J.GX < C - 4].sum()); pos = np.array(pos); t = np.arange(len(pos))
    b = pos[:, 0] < C - 6; a = pos[:, 0] > C + 6
    vb = np.polyfit(t[b], pos[b], 1)[0]; va = np.polyfit(t[a], pos[a], 1)[0]
    return dict(phi=phi, side=side, p_in=p_in, E=E, Eseen=float(Eseen), purity=float(pur), v_in_law=v_in.tolist(), v_out_law=v_out.tolist(), v_before=vb.tolist(), v_after=va.tolist(),
                back=back, inside=inside, a_in=a_in, a_out=a_out, n_before=int(b.sum()), n_after=int(a.sum()))
turn = lambda v: math.atan2(v[1], v[0])
import sys
PM = float(os.environ.get("PMAG", "0.5"))
for phi in ((0.0, 0.05, -0.05) if PM == 0.5 else (0.05, -0.05)):
    rs = [run(phi, +1, PM), run(phi, -1, PM)]; OUT[str(phi)] = rs; print("phi = %+.2f (gap 4 phi = %+.3f rad)" % (phi, 4 * phi))
    tot = 0.0; totl = 0.0
    for r in rs:
        tm = turn(r["v_after"]) - turn(r["v_before"]); tl = turn(r["v_out_law"]) - turn(r["v_in_law"])
        yb = ang_to(r["v_before"], (0, 1), r["a_in"]); ya = ang_to(r["v_after"], (0, 1), r["a_out"])
        xa = math.pi / 2 - 0 if phi == 0 else None
        to_x = ang_to(r["v_after"], (1, 0), r["a_out"]) * (-np.sign(r["v_after"][1]) * r["side"])   # positive: heading towards the shared +x link
        to_xl = ang_to(r["v_out_law"], (1, 0), r["a_out"]) * (-np.sign(r["v_out_law"][1]) * r["side"])
        tot += to_x; totl += to_xl
        print("   side y %s c: packet's kind kept %.5f, energy %.5f (law %.5f); fits on %d and %d steps; speed before %.4f (law %.4f)" % ("><"[r["side"] < 0], r["purity"], r["Eseen"], r["E"], r["n_before"], r["n_after"], r["v_before"][0], r["v_in_law"][0]))
        print("      turn in lattice terms %+.5f rad; law and the face's two kept numbers %+.5f%s" % (tm, tl, "" if phi == 0 else " (ratio %.4f)" % (tm / tl)))
        print("      angle to the shared y link, own lengths: before %.5f, after %.5f (differ by %+.5f)" % (yb, ya, ya - yb))
        print("      angle to the shared +x link after, towards it: %+.5f (law %+.5f); thrown back %.3f%%; weight in the window at the end %.4f" % (to_x, to_xl, 100 * r["back"], r["inside"]))
    print("   the two come together by %+.5f rad (law %+.5f); the gap is %+.5f%s" % (tot, totl, 4 * phi, "" if phi == 0 else "; ratio %.4f" % (tot / (4 * phi))), flush=True)
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
