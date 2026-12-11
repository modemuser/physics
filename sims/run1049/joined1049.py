"""Run 1049: the quaternion step joined to its own field (see lab_notes.md). usage: joined1049.py"""
import os, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
base = open(os.path.join(HERE, "..", "run1041", "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0]
NN = 48
for mass_ in (0.3,):
    pass
exec(base.replace("N = 32; m = 0.3", "N = %d; m = 0.3" % NN).replace('HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}', ''))
KF = 2 * np.pi * np.fft.fftfreq(N); GX = np.arange(N).reshape(N, 1, 1) * np.ones((N, N, N))


def avg8(f):
    for ax in range(3):
        f = 0.5 * (np.roll(f, 1, axis=ax) + np.roll(f, -1, axis=ax))
    return f


def ddx(f):
    return np.real(np.fft.ifftn(1j * KF.reshape(N, 1, 1) * np.fft.fftn(f)))


def momentum(phi):
    a = (np.abs(np.fft.fftn(phi, axes=(1, 2, 3))) ** 2).sum(axis=0); return float((a.sum(axis=(1, 2)) * KF).sum() / a.sum())


def set_mass(mm):
    global m
    m = mm


def make(mm, centre, U0, width=4.0):
    set_mass(mm); phi, wts, _ = packet(U0, width)
    return np.roll(phi, shift=centre, axis=(1, 2, 3)), wts


def forced_avg(mm, U, wts, h=1e-6):
    set_mass(mm); kk = KF; K = np.stack(np.meshgrid(kk, kk, kk, indexing="ij"), -1).reshape(-1, 3)
    return float(-(law(K, U + h) - law(K, U - h)) / (2 * h) @ wts.reshape(-1))


U0 = 0.02; g = 1.0; T = 50; t0 = time.time()
# J1: two bodies
masses = (0.3, 0.6); cs = ((N // 2 - 7, N // 2, N // 2), (N // 2 + 7, N // 2, N // 2)); bodies = [make(mm, c, U0)[0] for mm, c in zip(masses, cs)]
Uold = np.full((N,) * 3, U0); Ucur = Uold.copy(); rec = []; Pb = [momentum(b) for b in bodies]; P0 = list(Pb)
for t in range(T):
    V = avg8(Ucur); DV = ddx(V); s = np.zeros((N,) * 3); new = []; forces = []
    for b, mm in zip(bodies, masses):
        set_mass(mm); nb, am = step(b, V, True); s += am; new.append(nb); forces.append(float((am * DV).sum()))
    Unew = 2 * V - Uold + 2 * g * s; Pn = [momentum(b) for b in new]
    rec.append(dict(t=t, PA=Pn[0], PB=Pn[1], total=Pn[0] + Pn[1] - float((Unew * DV).sum()) / (2 * g), gainA=Pn[0] - Pb[0], gainB=Pn[1] - Pb[1], fA=forces[0], fB=forces[1]))
    bodies = new; Pb = Pn; Uold, Ucur = Ucur, Unew
tot = np.array([r["total"] for r in rec]); moved = max(abs(rec[-1]["PA"] - P0[0]), abs(rec[-1]["PB"] - P0[1]))
step_id = max(max(abs(r["gainA"] - r["fA"]), abs(r["gainB"] - r["fB"])) for r in rec)
OUT["J1"] = dict(total_swing=float(np.ptp(tot)), moved=float(moved), PA=rec[-1]["PA"] - P0[0], PB=rec[-1]["PB"] - P0[1], step_identity=float(step_id))
print("J1: two bodies: momentum gained in %d steps: A %+.4e, B %+.4e; total (with the field) swings by %.1e = %.1e of what moved; per step, gain - sum(amount x slope): %.1e   [%.0f s]" %
      (T, OUT["J1"]["PA"], OUT["J1"]["PB"], np.ptp(tot), np.ptp(tot) / moved, step_id, time.time() - t0), flush=True)
# J2, J4: a lone body
c = (N // 2,) * 3; phi0, wts = make(0.3, c, U0); res = {}
for gg in (g, 0.0):
    set_mass(0.3); phi = phi0.copy(); Uold = np.full((N,) * 3, U0); Ucur = Uold.copy(); w = []; neg = []; read = []
    for t in range(T):
        V = avg8(Ucur); rho = (np.abs(phi) ** 2).sum(axis=0); read.append(float((rho * V).sum()))
        phi, am = step(phi, V, True); w.append(float(am.sum())); neg.append(float(-am[am < 0].sum() / am.sum()))
        Unew = 2 * V - Uold + 2 * gg * am; Uold, Ucur = Ucur, Unew
    res[gg] = (np.array(w), np.array(neg), np.array(read))
w1, n1, r1 = res[g]; w0, n0, r0 = res[0.0]
f_read = np.array([forced_avg(0.3, u, wts) for u in r1[[0, 10, 25, 49]]])
OUT["J2"] = dict(with_own=[float(x) for x in w1[[0, 10, 25, 49]]], without=[float(x) for x in w0[[0, 10, 25, 49]]], read=[float(x) for x in r1[[0, 10, 25, 49]]], forced_at_read=[float(x) for x in f_read])
print("J2: lone body, written per step at steps 0, 10, 25, 49: with its own field %s; without %s" % (np.round(w1[[0, 10, 25, 49]], 6), np.round(w0[[0, 10, 25, 49]], 6)))
print("    field it reads (mean over the body): %s; forced amount at that field (law, averaged over the packet): %s; written over that: %s" %
      (np.round(r1[[0, 10, 25, 49]], 5), np.round(f_read, 6), np.round(w1[[0, 10, 25, 49]] / f_read, 4)))
print("J4: share of negative amounts, with its own field, steps 0, 10, 25, 49: %s; without: %s   [%.0f s]" % (np.array2string(n1[[0, 10, 25, 49]], precision=5), np.array2string(n0[[0, 10, 25, 49]], precision=5), time.time() - t0), flush=True)
OUT["J4"] = dict(with_own=[float(x) for x in n1[[0, 10, 25, 49]]], without=[float(x) for x in n0[[0, 10, 25, 49]]])
# J3: fall
Uext = U0 + 1e-4 * (GX - N // 2); slope = np.full((N,) * 3, 1e-4); gains = {}
for gg in (g, 0.0):
    set_mass(0.3); phi = phi0.copy(); Uold = np.zeros((N,) * 3); Ucur = np.zeros((N,) * 3); p0 = momentum(phi); ident = 0.0; pprev = p0; ams = []
    for t in range(T):
        own = avg8(Ucur); V = avg8(Uext) + own
        phi, am = step(phi, V, True); pn = momentum(phi); ams.append(float(am.sum()))
        if gg == 0.0:
            ident = max(ident, abs((pn - pprev) - float((am * avg8(slope)).sum()) * 1.0))
        pprev = pn; Unew = 2 * own - Uold + 2 * gg * am; Uold, Ucur = Ucur, Unew
    gains[gg] = (pn - p0, np.mean(ams), ident)
OUT["J3"] = dict(gain_own=float(gains[g][0]), gain_none=float(gains[0.0][0]), ratio=float(gains[g][0] / gains[0.0][0]), amount_ratio=float(gains[g][1] / gains[0.0][1]), identity=float(gains[0.0][2]))
print("J3: fall, slope 1e-4: momentum gained in %d steps: with own field %.5e, without %.5e, ratio %.4f; amounts ratio %.4f; without own field, gain - sum(amount x slope) per step: %.1e   [%.0f s]" %
      (T, gains[g][0], gains[0.0][0], gains[g][0] / gains[0.0][0], gains[g][1] / gains[0.0][1], gains[0.0][2], time.time() - t0))
json.dump(OUT, open(os.path.join(HERE, "res_joined.json"), "w"), indent=1)
