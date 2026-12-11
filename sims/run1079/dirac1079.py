"""Run 1079, T1: one dimension with four numbers per site; bound states of both steps against Dirac's equation of the field."""
import os, sys, json
import numpy as np
import pair1079 as Q
A = Q.A; HERE = Q.HERE; RES = {}

def run(name, kind, axis, m, Aw, s, n, U0=0.002):
    S = Q.Step(kind, axis, Q.moved1); x = np.arange(n) - n // 2; sgf = np.where(np.arange(n) % 2 == 0, 1.0, -1.0)
    C = lambda f: f / 2 + (np.roll(f, 1) + np.roll(f, -1)) / 4
    k = 2 * np.pi * np.fft.fftfreq(n); F = np.fft.fft(np.eye(n), axis=0); Pm = (np.conj(F.T) @ (k[:, None] * F)) / n
    V = U0 + Aw * np.exp(-x ** 2 / (2 * s ** 2)); Nc, Lr = A.NL(V)
    z = np.zeros(V.shape + (3,)); h = 1e-3; ex = z.copy(); ex[..., 0] = h
    rest = S.E_law(z, m, V); Minv = (S.E_law(ex, m, V) - 2 * rest + S.E_law(-ex, m, V)) / h ** 2; far = float(rest[0])
    I = np.eye(4 * n, dtype=complex).reshape(4, n, 4 * n)
    Pn, Mn, _ = S.step(I[:2], I[2:], V[:, None], m, sgf[:, None], False); Tm = np.concatenate([Pn, Mn]).reshape(4 * n, 4 * n)
    w, v = np.linalg.eig(Tm); E = -np.angle(w)
    wt = (np.abs(v.reshape(4, n, 4 * n)) ** 2).sum(axis=0); wt /= wt.sum(axis=0); inside = wt[np.abs(x) < max(4 * s, 40)].sum(axis=0)
    sel = np.nonzero((E > 0) & (E < far) & (inside > 0.9))[0]; sel = sel[np.argsort(E[sel])]
    def dirac(Mx, cx):
        Cm = np.diag(cx); K = 0.5 * (Pm @ Cm + Cm @ Pm); H = np.block([[K, np.diag(Mx)], [np.diag(Mx), -K]])
        ws, vs = np.linalg.eigh(H); rho = np.abs(vs[:n]) ** 2 + np.abs(vs[n:]) ** 2
        ins = rho[np.abs(x) < max(4 * s, 40)].sum(axis=0); ok = np.nonzero((ws > 0) & (ws < far) & (ins > 0.9))[0]
        return ws[ok], rho[:, ok]
    d_own = dirac(rest, np.sqrt(rest * Minv)); d_plain = dirac(m * Nc, Nc / Lr); far_plain = float((m * Nc)[0])
    print("%s, %s%s, background %g: rest energy far %.6f (m N = %.6f), centre %.6f; lattice bound states %d (two spin states each), Dirac %d" % (name, kind, "" if kind == "adopted" else " axis %s" % (axis,), U0, far, far_plain, rest.min(), len(sel), len(d_own[0])))
    out = []
    for i in range(min(3, len(sel) // 2)):
        pair = sel[2 * i:2 * i + 2]; b2 = far - E[pair]; b = b2.mean(); line = dict(binding=float(b), split=float(abs(b2[0] - b2[1]) / b))
        msg = "   level %d: binding %.6e, the two spin states differ by %.1e of it" % (i, b, line["split"])
        if i < len(d_own[0]):
            bo = far - d_own[0][i]; rho = wt[:, pair[0]]; line["own"] = float(b / bo - 1); line["w_own"] = float(np.abs(C(rho) - C(d_own[1][:, i])).sum()); msg += "; Dirac own law %+.2e (weight %.1e)" % (line["own"], line["w_own"])
        if i < len(d_plain[0]):
            bp = far_plain - d_plain[0][i]; line["plain"] = float(b / bp - 1); msg += "; Dirac plain %+.2e" % line["plain"]
        for kk in pair:
            ps = v[:, kk].reshape(4, n, 1); ps = ps / np.sqrt((np.abs(ps) ** 2).sum())
            _, _, a = S.step(ps[:2], ps[2:], V[:, None], m, sgf[:, None]); a = a[:, 0]; neg = lambda q: float(-q[q < 0].sum() / abs(q.sum()))
            line.setdefault("writes", []).append([float(a.sum()), neg(a), neg(C(a)), float(np.abs(a).max() / abs(a.sum()))])
            msg += "\n      a state of the pair writes %.5f; taken back at bare sites %.2e, through a site with its neighbours %.2e; largest single site %.1f of the total" % tuple(line["writes"][-1])
        out.append(line); print(msg, flush=True)
    RES["%s_%s_%s_%g" % (name, kind, "".join("%g" % a for a in axis), U0)] = out

for kind, axis in (("adopted", (0, 0, 1)), ("pair", (1, 0, 0)), ("pair", (0, 0, 1))):
    run("gentle", kind, axis, 0.2, 0.02, 30.0, 1024); run("gentle", kind, axis, 0.2, 0.02, 30.0, 1024, 1e-5)
    run("medium", kind, axis, 0.5, 0.3, 8.0, 512); run("steep", kind, axis, 0.5, 0.3, 3.0, 512)
    json.dump(RES, open(os.path.join(HERE, "res_dirac.json"), "w"), indent=1)
