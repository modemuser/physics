"""Run 1017: how compact a body can be before the taking back stops (see lab_notes.md).
usage: compact1017.py | N1017=192 compact1017.py ripple"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N = int(os.environ.get('N1017', 128))
T_RELAX, T_RAMP, T_HOLD = 40, 50, 30
AX = np.arange(N) - N // 2
R2 = AX[:, None, None] ** 2 + AX[None, :, None] ** 2 + AX[None, None, :] ** 2
C = (N // 2, N // 2, N // 2)


def cl(U):
    u = U / 2
    return (1 - u) / (1 + u) ** 3


def dtheta(U):
    """slope of the dwell angle in the field"""
    u = U / 2; c = cl(U)
    return (2 - u) / ((1 + u) ** 4 * np.sqrt(1 - c * c))


def avg8(f):
    for ax in range(3):
        f = 0.5 * (np.roll(f, 1, axis=ax) + np.roll(f, -1, axis=ax))
    return f


def local_beta(kappa_fn, S):
    """smallest b with b = rhs(b), by fixed-point iteration from zero; None if it does not settle below S"""
    b = 0.0
    for _ in range(2000):
        nb = kappa_fn(b)
        if not np.isfinite(nb) or nb >= S:
            return None
        if abs(nb - b) < 1e-14:
            return nb
        b = nb
    return b


def run(g, m, sigma, sudden=False):
    rho = np.where(R2 <= (3 * sigma) ** 2, np.exp(-R2 / (2 * sigma ** 2)), 0.0)
    rho /= rho.sum(); body = rho > 0
    Uold = np.zeros((N, N, N)); Ucur = np.zeros((N, N, N))
    hist = []; broke = None; bare = None
    for t in range(T_RELAX + T_RAMP + T_HOLD + 1):
        lam = 0.0 if t < T_RELAX else (1.0 if sudden else min(1.0, (t - T_RELAX) / T_RAMP))
        if t == T_RELAX:
            bare = float(Ucur[C])
        if lam > 0 and float(Ucur[body].min()) <= 0:
            i = np.unravel_index(np.argmin(np.where(body, Ucur, np.inf)), Ucur.shape)
            broke = dict(t=t, lam=lam, r=float(math.sqrt(R2[i])))
            break
        s = m * rho / (1 + Ucur / 2) ** 2
        if lam > 0:
            sw = np.zeros_like(rho); sw[body] = dtheta(Ucur[body]) * rho[body]
            s = s - lam * (1 if t % 2 == 0 else -1) * sw
        hist.append((t, lam, float(Ucur[C]), float(s.sum())))
        Unew = 2 * avg8(Ucur) - Uold + 2 * g * s
        Uold, Ucur = Ucur, Unew
    # the last two recorded steps
    (t1, l1, U1, s1), (t2, l2, U2, s2) = hist[-2], hist[-1]
    S = (U1 + U2) / 2; b = abs(U1 - U2) / 2; lam = l2; rc = float(rho[C])
    kappa = g * lam * rc / (2 * S ** 1.5) if lam > 0 else 0.0
    bl = local_beta(lambda x: g * lam * rc / 4 * (dtheta(S + x) + dtheta(S - x)), S) if lam > 0 else 0.0
    return dict(g=g, m=m, sigma=sigma, sudden=sudden, broke=broke, bare_field=bare, S=S, b=b, beta=b / S, kappa=kappa,
                b_local=bl, amount_over_mass=(s1 + s2) / 2 / m, rho_c=rc, lam=lam,
                bare_kappa=g * rc / (2 * bare ** 1.5), limit=1.19 / (g ** (1 / 3) * m))


def ripple(g, m, sigma, lam_end=1.0, eps=1e-3, U0=0.0):
    """a ripple of period four put in at step 90; its size at the centre from then on"""
    rho = np.where(R2 <= (3 * sigma) ** 2, np.exp(-R2 / (2 * sigma ** 2)), 0.0)
    rho /= rho.sum(); body = rho > 0
    Uold = np.full((N, N, N), U0); Ucur = Uold.copy(); Uc = []; kap = None
    T = N - 3 * sigma                                   # before the body's images in the periodic box are felt
    for t in range(T):
        lam = 0.0 if t < T_RELAX else lam_end * min(1.0, (t - T_RELAX) / T_RAMP)
        if t == 92:
            S = float(Ucur[C] + Uold[C]) / 2
            kap = g * lam * float(rho[C]) / (2 * S ** 1.5)
            mode = np.cos(np.pi * AX / 2)[:, None, None] * np.cos(np.pi * AX / 2)[None, :, None] * np.ones(N)[None, None, :]
            Ucur = Ucur + eps * S * mode * rho / rho[C]
        if lam > 0 and float(Ucur[body].min()) <= 0:
            break
        s = m * rho / (1 + Ucur / 2) ** 2
        if lam > 0:
            sw = np.zeros_like(rho); sw[body] = dtheta(Ucur[body]) * rho[body]
            s = s - lam * (1 if t % 2 == 0 else -1) * sw
        Uc.append(float(Ucur[C]))
        Unew = 2 * avg8(Ucur) - Uold + 2 * g * s
        Uold, Ucur = Ucur, Unew
    U = np.array(Uc)
    r = np.abs(U[8:] - 4 * U[6:-2] + 6 * U[4:-4] - 4 * U[2:-6] + U[:-8]) / 16     # the part of period four; smooth changes drop out
    ts = np.arange(8, len(U)) - 4                       # centred
    sel = ts >= 100
    env = np.sqrt(r[sel][:-1] ** 2 + r[sel][1:] ** 2); tt = ts[sel][:-1]      # even and odd steps hold the two phases of the ripple
    rate = float(np.polyfit(tt, np.log(env + 1e-300), 1)[0])
    return dict(g=g, m=m, sigma=sigma, lam=lam_end, U0=U0, kappa=kap, rate=rate, steps=len(U), first=float(env[0]), last=float(env[-1]))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "ripple":
        OUT = []
        for g, m, sigma, lam in ((0.3, 0.3, 6, 1.0), (0.3, 0.3, 8, 1.0), (0.3, 0.3, 12, 1.0), (0.3, 0.3, 8, 0.0), (0.03, 0.3, 8, 1.0)):
            r = ripple(g, m, sigma, lam); OUT.append(r)
            print(f"g = {g}, m = {m}, sigma = {sigma:2d}, lambda = {lam}: kappa at the centre {r['kappa']:.4f}; the ripple goes from {r['first']:.2e} to "
                  f"{r['last']:.2e} in {r['steps'] - 104} steps: rate {r['rate']:+.4f} per step, rate / kappa "
                  f"{r['rate'] / r['kappa'] if r['kappa'] else float('nan'):.2f}; asinh(kappa) = {math.asinh(r['kappa']):.4f}", flush=True)
        json.dump(OUT, open(os.path.join(HERE, "res_ripple.json"), "w"))
        sys.exit()
    if len(sys.argv) > 1 and sys.argv[1] == "threshold":
        OUT = []
        for sigma, U0s in ((6, (0.0, 0.006, 0.012, 0.03)), (12, (0.0, 0.003, 0.006, 0.012))):
            loss = -ripple(0.3, 0.3, sigma, 0.0)["rate"]
            print(f"sigma = {sigma}: without the taking back the ripple shrinks by {loss:.4f} per step; sigma^2 x loss = {sigma ** 2 * loss:.2f}", flush=True)
            for U0 in U0s:
                r = ripple(0.3, 0.3, sigma, 1.0, U0=U0); r["loss"] = loss; OUT.append(r)
                print(f"   U0 = {U0}: kappa {r['kappa']:.4f} (kappa sigma^2 = {r['kappa'] * sigma ** 2:.2f}); rate {r['rate']:+.4f}; kappa - loss = {r['kappa'] - loss:+.4f}; "
                      f"(rate - (kappa - loss)) / kappa = {(r['rate'] - r['kappa'] + loss) / r['kappa']:+.2f}", flush=True)
        json.dump(OUT, open(os.path.join(HERE, "res_threshold.json"), "w"))
        sys.exit()
    OUT = []
    cases = [(0.3, 0.3, s, False) for s in (12, 8, 6, 5, 4, 3)]
    cases += [(0.03, 0.3, s, False) for s in (12, 8, 6)] + [(0.3, 0.15, s, False) for s in (12, 8, 6)]
    cases += [(0.3, 0.3, s, True) for s in (12, 8, 5)]
    for g, m, sigma, sudden in cases:
        t0 = time.time(); r = run(g, m, sigma, sudden); OUT.append(r)
        end = (f"field reached flat at step {r['broke']['t']} (lambda {r['broke']['lam']:.2f}, {r['broke']['r']:.1f} sites from the centre)"
               if r["broke"] else "field stayed above flat")
        bl = "none" if r["b_local"] is None else f"{r['b_local']:.3e} (ratio {r['b'] / r['b_local']:.3f})"
        print(f"g = {g}, m = {m}, sigma = {sigma:2d}{' sudden' if sudden else '       '}: sigma m g^(1/3) = {sigma * m * g ** (1 / 3):.2f} (bare limit 1.19); "
              f"bare field {r['bare_field']:.3e}, bare kappa {r['bare_kappa']:.3f}; {end}\n"
              f"     last two steps (lambda {r['lam']:.2f}): smooth field {r['S']:.3e} ({r['S'] / r['bare_field']:.2f} x bare), swing {r['b']:.3e}, "
              f"beta {r['beta']:.3f}, kappa {r['kappa']:.3f}; swing by the local equation {bl}; "
              f"mean amount / mass {r['amount_over_mass']:.3f}   [{time.time() - t0:.0f} s]", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_compact.json"), "w"))
