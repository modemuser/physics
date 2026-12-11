"""Run 1024: two bodies with the adopted step, joined to their field in three dimensions (see lab_notes.md).
usage: two1024.py [forced | paper1 | bare]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
import adopted1023 as A
J = A.J; N = A.N


def run(rule, g=3.0, masses=(0.3, 0.6), U0=0.02, t_end=90):
    cs = ((N / 2 - 15.0, N / 2, N / 2), (N / 2 + 15.0, N / 2, N / 2))
    kx = 1j * J.KF.reshape(N, 1, 1)
    bodies = []
    for m, c in zip(masses, cs):
        u, _ = A.spinor((0.0, 0.0, 0.0), m, U0)
        P, M, _ = A.project(*A.packet((0.0, 0.0, 0.0), c, 7.0, u), m, U0)
        bodies.append([P, M])
    Uold = np.full((N,) * 3, U0); Ucur = Uold.copy(); rec = []
    Pb = [J.mean_momentum(*b)[0] for b in bodies]
    for t in range(t_end + 1):
        V = J.avg8(Ucur); DV = np.real(np.fft.ifftn(kx * np.fft.fftn(V)))
        s = np.zeros((N,) * 3); new = []; row = dict(t=t, PA=Pb[0], PB=Pb[1])
        for i, ((P, M), m) in enumerate(zip(bodies, masses)):
            rho = A.density(P, M)
            want = float((rho * A.forced(np.zeros(3), m, V)).sum())
            P2, M2, si = A.step3(P, M, V, m, 1 if t % 2 == 0 else -1)
            if rule == "paper1":
                rm = A.density(*J.moved(P, M)); si = m * rm * (1 - V / 2)
            elif rule == "bare":
                rm = A.density(*J.moved(P, M)); si = m * rm
            s += si; new.append([P2, M2])
            row[f"w{i}"] = float(si.sum()); row[f"want{i}"] = want; row[f"force{i}"] = float((si * DV).sum()); row[f"least{i}"] = float(si.min())
            row[f"V{i}"] = float((rho * V).sum())
        Unew = 2 * V - Uold + 2 * g * s
        Pn = [J.mean_momentum(*b)[0] for b in new]
        row.update(total=Pn[0] + Pn[1] - float((Unew * DV).sum()) / (2 * g), gainA=Pn[0] - Pb[0], gainB=Pn[1] - Pb[1])
        rec.append(row)
        bodies = new; Pb = Pn; Uold, Ucur = Ucur, Unew
    return rec


def alike(m, shape, g=3.0, width=7.0, U0=0.02, amp=2e-3, T=100):
    """one body in a field from outside with a slope, with and without a field of its own"""
    Cw = (N // 2,) * 3
    Uext = U0 + amp * np.sin(2 * np.pi * (J.GX - N // 2) / N) if shape == "sine" else U0 + 1e-4 * (J.GX - N // 2)
    u, _ = A.spinor((0.0, 0.0, 0.0), m, U0)
    P0, M0, _ = A.project(*A.packet((0.0, 0.0, 0.0), Cw, width, u), m, U0)
    res = {}
    for gg in (g, 0.0):
        P, M = P0.copy(), M0.copy(); Uold = np.zeros((N,) * 3); Ucur = np.zeros((N,) * 3); rec = []
        for t in range(T):
            own = J.avg8(Ucur); V = J.avg8(Uext) + own
            rho = A.density(P, M)
            rec.append([t, J.mean_momentum(P, M)[0], float(((J.GX - N // 2) * rho).sum()), 0.0, float((rho * own).sum()), float(own[Cw])])
            P, M, s = A.step3(P, M, V, m, 1 if t % 2 == 0 else -1)
            rec[-1][3] = float(s.sum()); rec[-1].append(float((rho * (J.GX - N // 2) ** 2).sum()))
            Unew = 2 * J.avg8(Ucur) - Uold + 2 * gg * s
            Uold, Ucur = Ucur, Unew
        rec = np.array(rec); sel = rec[:, 0] >= 40
        pd, ac = [], []
        for par in (0, 1):
            q = sel & (rec[:, 0] % 2 == par)
            pd.append(np.polyfit(rec[q, 0], rec[q, 1], 1)[0]); ac.append(2 * np.polyfit(rec[q, 0], rec[q, 2], 2)[0])
        res[gg] = dict(amount=float(rec[sel, 3].mean()), least=float(rec[sel, 3].min()), most=float(rec[sel, 3].max()), pdot=float(np.mean(pd)), acc=float(np.mean(ac)),
                       own=float(rec[sel, 4].mean()), own_centre=float(rec[sel, 5].mean()), width_end=float(np.sqrt(rec[-1, 6] - rec[-1, 2] ** 2)))
    return res[g], res[0.0]


if __name__ == "__main__" and sys.argv[1:2] == ["alike"]:
    OUT = {}; shape = sys.argv[2] if len(sys.argv) > 2 else "sine"
    for m in (0.3, 0.6):
        t0 = time.time(); a, b = alike(m, shape); OUT[str(m)] = dict(own=a, none=b)
        print(f"m = {m}: own field, mean over the body {a['own']:.5f} (at the centre {a['own_centre']:.5f}); amount with own field {a['amount']:.5f} (between {a['least']:.5f} and {a['most']:.5f}), "
              f"without {b['amount']:.5f}\n   own field over none: amount {a['amount'] / b['amount']:.4f} (1 - U_own = {1 - a['own']:.4f}); gain of momentum {a['pdot'] / b['pdot']:.4f}; "
              f"acceleration of the centre {a['acc'] / b['acc']:.4f} (1 - 4 U_own = {1 - 4 * a['own']:.4f}; amount ratio x (1 - 3 U_own) = {a['amount'] / b['amount'] * (1 - 3 * a['own']):.4f}); "
              f"width along the slope at the end {a['width_end']:.1f} against {b['width_end']:.1f} sites   [{time.time() - t0:.0f} s]", flush=True)
    json.dump(OUT, open(os.path.join(HERE, f"res_alike_{shape}.json"), "w"))
    sys.exit()

if __name__ == "__main__":
    rules = sys.argv[1:] or ["forced", "paper1", "bare"]; OUT = {}
    for rule in rules:
        t0 = time.time(); rec = run(rule); OUT[rule] = rec
        gain = max(abs(rec[-1]["PA"] - rec[0]["PA"]), abs(rec[-1]["PB"] - rec[0]["PB"]))
        tot = np.array([r["total"] for r in rec]); d = np.abs(tot - tot[0])
        print(f"{rule}: momentum gained: first body {rec[-1]['PA'] - rec[0]['PA']:+.4e}, second {rec[-1]['PB'] - rec[0]['PB']:+.4e}; "
              f"largest change of the total over the gain {d.max() / gain:.2e}, at the end {d[-1] / gain:.2e}   [{time.time() - t0:.0f} s]", flush=True)
        for i in (0, 1):
            w = np.array([r[f"w{i}"] for r in rec]); want = np.array([r[f"want{i}"] for r in rec])
            err = max(abs(r["gainA" if i == 0 else "gainB"] - r[f"force{i}"]) for r in rec)
            late = slice(60, None)
            print(f"   body {i + 1}: writes between {w[10:].min():+.5f} and {w[10:].max():+.5f} per step; largest change from step to step {np.abs(np.diff(w[10:]) / w[11:]).max():.1e} of it; "
                  f"last 30 steps: {w[late].mean():.5f}, forced amount of the law at the field read {want[late].mean():.5f} (ratio {w[late].mean() / want[late].mean():.4f}); "
                  f"field read, mean over the body, at the end {rec[-1][f'V{i}']:.4f}; least amount at any site {min(r[f'least{i}'] for r in rec):+.1e}; "
                  f"largest |gain in a step - sum of amount x slope| / gain {err / gain:.1e}", flush=True)
        if rule == "forced":
            W = np.mean([r["w0"] + r["w1"] for r in rec[60:]])
            est = 5.4442e-3 * (W / 0.853) ** 2
            print(f"   the two write {W:.4f} per step; clock alone (run 1018): 0.853, first body gained 5.444e-3; scaled by the square: {est:.4e}; "
                  f"measured over that {(rec[-1]['PA'] - rec[0]['PA']) / est:.3f}", flush=True)
    json.dump(OUT, open(os.path.join(HERE, f"res_{'_'.join(rules)}.json"), "w"))
