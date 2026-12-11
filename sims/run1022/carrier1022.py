"""Run 1022: another way to carry the ruler (see lab_notes.md).
usage: carrier1022.py waves | joined [uniform field] | lone | fall3d"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
what = sys.argv[1]; OUT = {}


def NL(U):
    u = U / 2
    return (1 - u) / (1 + u), (1 + u) ** 2


def cl(U):
    N, L = NL(U); return N / L


def dcl(U):
    u = U / 2
    return (u - 2) / (1 + u) ** 4


# ---------- one dimension, on the lattice
def flip_x(R, L, a):
    c, s = np.cos(a), np.sin(a)
    return c * R - 1j * s * L, -1j * s * R + c * L


def flip_y(R, L, a):
    c, s = np.cos(a), np.sin(a)
    return c * R - s * L, s * R + c * L


def step_new(R, L, V, m, sg):
    """half the mass flip, the dwell flip, half the mass flip, the move; returns the new amplitudes and the amount"""
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(cl(V), 1.0); sn = np.sqrt(1 - c * c)
    dmu = m * (1 + u)
    ox1 = 2 * np.real(np.conj(R) * L)
    R, L = flip_x(R, L, mu / 2)
    oy = 2 * np.imag(np.conj(R) * L)
    R, L = flip_y(R, L, sg * np.arccos(c))
    ox2 = 2 * np.real(np.conj(R) * L)
    R, L = flip_x(R, L, mu / 2)
    with np.errstate(divide="ignore", invalid="ignore"):
        dwell = np.where(sn > 0, sg * dcl(V) * oy / np.where(sn > 0, sn, 1), 0.0)      # -sg theta' oy, theta' = -c'/sin(theta)
    s = -dmu * (ox1 + ox2) / 2 + dwell
    return np.roll(R, 1), np.roll(L, -1), s


def step_old(R, L, V, m, sg):
    """the present walk: one flip by mu + theta or mu - theta, mu = m x clock, then the move"""
    u = V / 2; c = np.minimum(cl(V), 1.0)
    dth = -dcl(V) / np.sqrt(1 - c * c)
    s = -(-m / (1 + u) ** 2 + sg * dth) * 2 * np.real(np.conj(R) * L)
    R, L = flip_x(R, L, m * (1 - u) / (1 + u) + sg * np.arccos(c))
    return np.roll(R, 1), np.roll(L, -1), s


def W_new(p, m, U, sg):
    N_, L_ = NL(U); mu = m * L_; th = math.acos(min(1.0, N_ / L_))
    sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]], complex); I2 = np.eye(2)
    rot = lambda g, a: math.cos(a) * I2 - 1j * math.sin(a) * g
    return np.diag([np.exp(-1j * p), np.exp(1j * p)]) @ rot(sx, mu / 2) @ rot(sy, sg * th) @ rot(sx, mu / 2)


def W_old(p, m, U, sg):
    N_, L_ = NL(U); a = m * N_ + sg * math.acos(min(1.0, N_ / L_))
    c, s = math.cos(a), math.sin(a)
    return np.array([[np.exp(-1j * p) * c, -1j * np.exp(-1j * p) * s], [-1j * np.exp(1j * p) * s, np.exp(1j * p) * c]])


def packet(Wfun, m, U0, p0, centre, n, width):
    PK = 2 * np.pi * np.fft.fftfreq(n)
    env = np.exp(-0.5 * ((((PK - p0 + np.pi) % (2 * np.pi)) - np.pi) * width) ** 2)
    R = np.zeros(n, complex); L = np.zeros(n, complex)
    for i in np.nonzero(env > 1e-14)[0]:
        p = PK[i]
        w, v = np.linalg.eig(Wfun(p, m, U0, -1) @ Wfun(p, m, U0, +1))
        k = int(np.argmin(np.angle(w)))
        j = 0 if abs(v[0, k]) > 1e-9 else 1
        u = v[:, k] / (v[j, k] / abs(v[j, k]))
        ph = np.exp(-1j * p * centre)
        R[i] = env[i] * u[0] * ph; L[i] = env[i] * u[1] * ph
    R = np.fft.ifft(R); L = np.fft.ifft(L)
    nrm = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum()))
    return R / nrm, L / nrm


def arriving(U):
    return 0.5 * (np.roll(U, 1) + np.roll(U, -1))


if what == "waves":
    # one dimension: the law
    rng = np.random.default_rng(1); worst = 0.0
    for _ in range(200):
        m, U, p = rng.uniform(0, 1.2), rng.uniform(1e-4, 0.3), rng.uniform(-3, 3)
        N_, L_ = NL(U); mu = m * L_; c = N_ / L_
        w = np.linalg.eigvals(W_new(p, m, U, -1) @ W_new(p, m, U, +1))
        worst = max(worst, abs(w.real[0] - (1 - 2 * c * c * (1 - math.cos(mu) ** 2 * math.cos(p) ** 2))))
    print(f"one dimension, 200 random cases: largest |cos 2E - (1 - 2 cos^2(theta)(1 - cos^2(mu) cos^2(p)))| = {worst:.1e}")
    OUT["law_1d"] = worst
    # three dimensions: (P, M) each two complex numbers; move = diag(w(p), w(p)^dagger); mass flip a real turn of P into M;
    # dwell flip the same with the imaginary unit and the other sign pattern
    SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex); I2 = np.eye(2)
    def e(sig, q): return math.cos(q) * I2 - 1j * math.sin(q) * sig
    def W3(p, m, U, sg):
        N_, L_ = NL(U); mu = m * L_; th = math.acos(min(1.0, N_ / L_))
        w = e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2]); Z = np.zeros((2, 2))
        move = np.block([[w, Z], [Z, w.conj().T]])
        massh = np.block([[math.cos(mu / 2) * I2, -math.sin(mu / 2) * I2], [math.sin(mu / 2) * I2, math.cos(mu / 2) * I2]])
        dwell = np.block([[math.cos(th) * I2, -1j * sg * math.sin(th) * I2], [-1j * sg * math.sin(th) * I2, math.cos(th) * I2]])
        return massh @ dwell @ massh @ move, massh, dwell, move
    GM = np.block([[np.zeros((2, 2)), -1j * I2], [1j * I2, np.zeros((2, 2))]])     # generator of the mass flip
    GD = np.block([[np.zeros((2, 2)), I2], [I2, np.zeros((2, 2))]])               # generator of the dwell flip
    worst = 0.0; worst_s = 0.0
    for _ in range(200):
        m, U = rng.uniform(0, 1.2), rng.uniform(1e-4, 0.3); p = rng.uniform(-3, 3, 3)
        N_, L_ = NL(U); mu = m * L_; c = N_ / L_
        r = math.cos(p[0]) * math.cos(p[1]) * math.cos(p[2]) - math.sin(p[0]) * math.sin(p[1]) * math.sin(p[2])
        Wp, mh, dp, mv = W3(p, m, U, +1); Wm, _, dm, _ = W3(p, m, U, -1)
        w, v = np.linalg.eig(Wm @ Wp)
        worst = max(worst, np.abs(w.real - (1 - 2 * c * c * (1 - math.cos(mu) ** 2 * r * r))).max())
        # the amounts of the two steps in one eigenstate
        k = int(np.argmin(np.angle(w))); psi = v[:, k] / np.linalg.norm(v[:, k])
        h = 1e-6; dmu = m * (1 + U / 2); dth = -dcl(U) / math.sqrt(1 - c * c)
        am = []
        for sg, st, dw in ((1, psi, dp), (-1, Wp @ psi, dm)):
            a = mv @ st; o1 = np.vdot(a, GM @ a).real
            a = mh @ a; od = np.vdot(a, GD @ a).real
            a = dw @ a; o2 = np.vdot(a, GM @ a).real
            am.append(-dmu * (o1 + o2) / 2 - sg * dth * od)
        worst_s = max(worst_s, abs(am[0] - am[1]) / (abs(am[0]) + abs(am[1]) + 1e-300))
    print(f"three dimensions, 200 random cases: largest |cos 2E - (1 - 2 cos^2(theta)(1 - cos^2(mu) r^2))| = {worst:.1e}; "
          f"largest difference of the two steps' amounts over their sum {worst_s:.1e}")
    OUT["law_3d"] = worst; OUT["amounts_3d"] = worst_s
    # one dimension: amounts as the field goes flat, both walks
    for name, m, p in (("at rest", 0.2, 0.0), ("moving", 0.2, 0.1), ("light", 0.0, 0.1)):
        for U in (1e-2, 1e-4, 1e-6):
            row = {}
            for walk, Wf in (("present", W_old), ("candidate", W_new)):
                w, v = np.linalg.eig(Wf(p, m, U, -1) @ Wf(p, m, U, +1))
                cand = [i for i in range(2) if np.angle(w[i]) <= 1e-15]
                k = cand[0]; psi = v[:, k] / np.linalg.norm(v[:, k])
                R = np.array([psi[0]]); L = np.array([psi[1]]); am = []
                for sg in (1, -1):
                    f = step_new if walk == "candidate" else step_old
                    # one site: the move is the phase of the plane wave
                    R2, L2, s = f(R, L, np.array([U]), m, sg)
                    am.append(float(s[0])); R, L = R2 * np.exp(-1j * p), L2 * np.exp(1j * p)
                row[walk] = am
            print(f"{name}, field {U:g}: present walk writes {row['present'][0]:+.4f}, {row['present'][1]:+.4f}; candidate {row['candidate'][0]:+.5f}, {row['candidate'][1]:+.5f}")
            OUT[f"{name}_{U:g}"] = row

elif what == "joined":
    n, WIDTH, g = 16384, 300.0, 1e-4
    U0 = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-6
    PK = 2 * np.pi * np.fft.fftfreq(n)
    D = lambda f: np.real(np.fft.ifft(1j * PK * np.fft.fft(f)))
    mom = lambda R, L: float((PK * (np.abs(np.fft.fft(R)) ** 2 + np.abs(np.fft.fft(L)) ** 2)).sum() / (np.abs(np.fft.fft(R)) ** 2 + np.abs(np.fft.fft(L)) ** 2).sum())
    cases = [("a pulse of light through a body", [(0.0, 0.1, n // 2 - 1000), (0.2, 0.0, n // 2)], 2400),
             ("two bodies at rest", [(0.1, 0.0, n // 2 - 750), (0.2, 0.0, n // 2 + 750)], 2500),
             ("two bodies in motion", [(0.1, 0.05, n // 2 - 750), (0.2, -0.05, n // 2 + 750)], 2500)]
    for name, specs, t_end in cases:
        bodies = [list(packet(W_new, m, U0, p0, x, n, WIDTH)) + [m] for m, p0, x in specs]
        Uold = np.full(n, U0); Ucur = Uold.copy(); rec = []; written = [[], []]; Uc = []
        Pb = [mom(b[0], b[1]) for b in bodies]; c2 = specs[1][2]
        for t in range(t_end + 1):
            V = arriving(Ucur); sg = 1 if t % 2 == 0 else -1
            s = np.zeros(n); new = []
            for i, (R, L, m) in enumerate(bodies):
                R2, L2, si = step_new(R, L, V, m, sg)
                s += si; written[i].append(float(si.sum())); new.append([R2, L2, m])
            Unew = 2 * V - Uold + 2 * g * s
            Pn = [mom(b[0], b[1]) for b in new]
            rec.append((Pb[0], Pb[1], Pn[0] + Pn[1] - float((Unew * D(V)).sum()) / (2 * g)))
            Uc.append(float(Ucur[c2]))
            bodies = new; Pb = Pn; Uold, Ucur = Ucur, Unew
        rec = np.array(rec); Wr = np.array(written); Uc = np.array(Uc)
        below = float(min(Uc.min(), 0.0))
        moved = max(np.abs(rec[:, 0] - rec[0, 0]).max(), np.abs(rec[:, 1] - rec[0, 1]).max())
        d = np.abs(rec[:, 2] - rec[0, 2]).max() / moved
        late = slice(200, None)
        jump = [float((np.abs(np.diff(Wr[i][late])) / np.abs(Wr[i][late][1:])).max()) for i in (0, 1)]
        alt = np.abs(Uc[2:] - 2 * Uc[1:-1] + Uc[:-2]) / 4
        OUT[name] = dict(moved=float(moved), total=float(d), least=[float(Wr[0][late].min()), float(Wr[1][late].min())], jump=jump,
                         alt=float(alt[200:].max() / (Uc[-1] - U0)))
        for tq in (50, 300, 1000):
            i = 1; seg = Wr[i][tq:tq + 20]
            print(f"   body 2 near step {tq}: amount {seg.mean():+.5f}, change from step to step over the amount {np.abs(np.diff(seg)).max() / abs(seg.mean()):.2e}; field at its centre {Uc[tq]:.5f}")
        print(f"{name}: momentum moved {moved:.4e}; largest change of the total / moved {d:.2e}\n"
              f"   least amount written in a step: {Wr[0][late].min():+.5f} and {Wr[1][late].min():+.5f} (largest {Wr[0][late].max():+.5f}, {Wr[1][late].max():+.5f}); "
              f"largest change from one step to the next, over the amount: {jump[0]:.1e}, {jump[1]:.1e}\n"
              f"   the field at the second body's centre: alternating part over its change {alt[200:].max() / (Uc[-1] - U0):.1e}", flush=True)

elif what == "lone":
    n, WIDTH, g, U0, m, T = 4096, 40.0, 1e-5, 1e-3, 0.2, 400

    def lone(Wf, stepf, coupling, field0):
        R, L = packet(Wf, m, field0, 0.0, n // 2, n, WIDTH)
        Uold = np.full(n, field0); Ucur = Uold.copy(); Wr = []; Sc = []
        rho2 = float(((abs(R) ** 2 + abs(L) ** 2) ** 2).sum())
        for t in range(T):
            V = arriving(Ucur)
            R, L, s = stepf(R, L, V, m, 1 if t % 2 == 0 else -1)
            Wr.append(float(s.sum())); Sc.append(float(V[n // 2]))
            Unew = 2 * V - Uold + 2 * coupling * s
            Uold, Ucur = Ucur, Unew
        return float(np.mean(Sc[-40:])), float(np.mean(Wr[-40:])), float(min(Wr[-40:])), float(max(Wr[-40:])), rho2

    for walk, Wf, stepf in (("present", W_old, step_old), ("candidate", W_new, step_new)):
        S, amount, lo, hi, rho2 = lone(Wf, stepf, g, U0)
        _, base, _, _, _ = lone(Wf, stepf, 0.0, S)                 # the same walk with no field of its own, in a field S
        OUT[walk] = dict(S=S, amount=amount, base=base, excess=amount / base - 1, formula=g * rho2 / (4 * S * S) / m, least=lo, most=hi)
        print(f"{walk} walk: field read at the centre {S:.5f}; writes {amount:.6f} per step (between {lo:+.4f} and {hi:+.4f}); "
              f"the same walk with no field of its own in that field: {base:.6f}; excess {amount / base - 1:+.5f}; "
              f"g sum rho^2 / (4 S^2 m) = {g * rho2 / (4 * S * S) / m:.5f}", flush=True)
if what == "fall3d":
    sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
    import joined1014 as J
    n = J.N; Cw = (n // 2,) * 3
    g, m, width, U0, A, T = 0.0275, 1.2, 7.0, 3e-4, 1e-4, 106
    Uext = U0 + A * np.sin(2 * np.pi * (J.GX - n // 2) / n)

    def dwell(P, M, c, sn, sg):
        return c * P - 1j * sg * sn * M, c * M - 1j * sg * sn * P

    def step3(P, M, V, sg):
        """move, half the mass flip, the dwell flip, half the mass flip; returns amplitudes and the forced amount"""
        u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(cl(V), 1.0); sn = np.sqrt(1 - c * c)
        P, M = J.moved(P, M)
        o1 = 2 * np.imag(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
        P, M = J.flip(P, M, mu / 2)
        od = 2 * np.real(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
        P, M = dwell(P, M, c, sn, sg)
        o2 = 2 * np.imag(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
        P, M = J.flip(P, M, mu / 2)
        s = -m * (1 + u) * (o1 + o2) / 2 + sg * dcl(V) * od / sn
        return P, M, s

    def start():
        # a bell at rest, cleaned of the wrong branch by two steps in the uniform field U0
        N_, L_ = NL(U0); mu = m * L_; c = N_ / L_
        P, M = J.packet(Cw, width, np.array([1.0, 0.0, 0.0, 0.0]))
        V0 = np.full((n,) * 3, U0)
        KX, KY, KZ = np.meshgrid(J.KF, J.KF, J.KF, indexing="ij")
        r = np.cos(KX) * np.cos(KY) * np.cos(KZ) - np.sin(KX) * np.sin(KY) * np.sin(KZ)
        E2 = np.arccos(np.clip(1 - 2 * c * c * (1 - math.cos(mu) ** 2 * r * r), -1, 1))
        den = -2j * np.sin(E2); ok = np.abs(den) > 1e-9
        fac = np.where(ok, 1 / np.where(ok, den, 1), 0); ph = np.exp(1j * E2)
        for _ in range(3):                                # repeat: the start is not near the right branch
            P1, M1, _ = step3(P, M, V0, +1); P2, M2, _ = step3(P1, M1, V0, -1)
            out = []
            for A0, B0 in ((P, P2), (M, M2)):
                out.append(np.stack([np.fft.ifftn((np.fft.fftn(B0[k]) - ph * np.fft.fftn(A0[k])) * fac) for k in range(2)]))
            nrm = math.sqrt(float((abs(out[0]) ** 2).sum() + (abs(out[1]) ** 2).sum()))
            P, M = out[0] / nrm, out[1] / nrm
        return P, M

    P0, M0 = start()
    for gg in (g, 0.0):
        P, M = P0.copy(), M0.copy()
        Uold = np.zeros((n,) * 3); Ucur = np.zeros((n,) * 3); rec = []
        for t in range(T):
            V = J.avg8(Uext + Ucur); sg = 1 if t % 2 == 0 else -1
            DV = np.real(np.fft.ifftn(1j * J.KF.reshape(n, 1, 1) * np.fft.fftn(V)))
            rho = (abs(P) ** 2).sum(axis=0) + (abs(M) ** 2).sum(axis=0)
            p_now = J.mean_momentum(P, M)[0]; x_now = float(((J.GX - n // 2) * rho).sum())
            P, M, s = step3(P, M, V, sg)
            rec.append((t, p_now, x_now, float(s.sum()), float((s * DV).sum())))
            Unew = 2 * J.avg8(Ucur) - Uold + 2 * gg * s
            Uold, Ucur = Ucur, Unew
        rec = np.array(rec)
        sel = (rec[:, 0] >= 40) & (rec[:, 0] < 104)
        pd, ac = [], []
        for par in (0, 1):
            q = sel & (rec[:, 0] % 2 == par)
            pd.append(np.polyfit(rec[q, 0], rec[q, 1], 1)[0]); ac.append(2 * np.polyfit(rec[q, 0], rec[q, 2], 2)[0])
        res = dict(amount=float(rec[sel, 3].mean()), least=float(rec[sel, 3].min()), most=float(rec[sel, 3].max()), force=float(rec[sel, 4].mean()),
                   pdot=float(np.mean(pd)), acc=float(np.mean(ac)), step_err=float(np.abs(np.diff(rec[:, 1]) - rec[:-1, 4]).max()),
                   step_gain=float(np.abs(np.diff(rec[:, 1])).max()))
        OUT[f"g{gg}"] = res
        print(f"coupling {gg}: forced amount {res['amount']:.5f} (between {res['least']:+.5f} and {res['most']:+.5f}); gain of momentum per step {res['pdot']:.4e}; "
              f"sum of (amount x slope) {res['force']:.4e}; acceleration of the centre {res['acc']:.3e}\n"
              f"   step by step: largest |gain - (amount x slope)| = {res['step_err']:.1e} (largest gain in a step {res['step_gain']:.1e})", flush=True)
    a, b = OUT[f"g{g}"], OUT["g0.0"]
    print(f"own field over none: forced amount {a['amount'] / b['amount']:.4f}, gain of momentum {a['pdot'] / b['pdot']:.4f}, acceleration of the centre {a['acc'] / b['acc']:.4f}")
json.dump(OUT, open(os.path.join(HERE, f"res_{what}{'_U' + sys.argv[2] if len(sys.argv) > 2 else ''}.json"), "w"))
