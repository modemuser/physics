"""Run 1005 engine: the always-move rule on the body-centred lattice.

E[i,j,l] is the site (2i, 2j, 2l), O[i,j,l] the site (2i+1, 2j+1, 2l+1). One tick:
    E(t+1) = 2 (1 - kE(t+1)) up(O(t))   - E(t-1)
    O(t+1) = 2 (1 - kO(t+1)) down(E(t)) - O(t-1)
Sheet A: E at even ticks, O at odd ticks. Sheet B: the rest.
usage: bcc1005.py case N T t_ramp tag     (cases: see CASES)
"""
import sys, os, json, time, math
import numpy as np

G0 = 1.3932039297


def down(f):
    for ax in range(3):
        f = 0.5 * (f + np.roll(f, -1, axis=ax))
    return f


def up(g):
    for ax in range(3):
        g = 0.5 * (g + np.roll(g, 1, axis=ax))
    return g


def ramp(t, t_ramp):
    return 1.0 if t >= t_ramp else float(np.sin(0.5 * np.pi * t / t_ramp) ** 2)


def site(p, N):
    """BCC site p = (x, y, z), all of one parity -> ('E' or 'O', index tuple)."""
    x, y, z = p
    assert (x - y) % 2 == 0 and (x - z) % 2 == 0, p
    if x % 2 == 0:
        return "E", ((x // 2) % N, (y // 2) % N, (z // 2) % N)
    return "O", (((x - 1) // 2) % N, ((y - 1) // 2) % N, ((z - 1) // 2) % N)


def pattern_x(t, steps):
    """x position after t ticks of a walker whose x steps repeat the list `steps` (+1 / -1)."""
    q, r = divmod(t, len(steps))
    return q * sum(steps) + sum(steps[:r])


def gauss_blob(center, sigma, K, N, cut=4.0):
    """Gaussian over all BCC sites near `center` (in sites), sum of k = K. Returns sparse E and O parts."""
    h = int(math.ceil(cut * sigma))
    out = {}
    w_all = []
    for name, off in (("E", 0), ("O", 1)):
        ax = []
        for c in center:
            b = int(math.floor(c / 2))
            ax.append(np.arange(b - h // 2 - 1, b + h // 2 + 2))
        g = [np.exp(-0.5 * ((2 * a + off - c) / sigma) ** 2) for a, c in zip(ax, center)]
        w = g[0][:, None, None] * g[1][None, :, None] * g[2][None, None, :]
        I, J, L = np.meshgrid(ax[0] % N, ax[1] % N, ax[2] % N, indexing="ij")
        out[name] = [(I.ravel(), J.ravel(), L.ravel()), w.ravel()]
        w_all.append(w.sum())
    tot = sum(w_all)
    for name in out:
        out[name][1] = out[name][1] * (K / tot)
    return out


def make_case(case, N, T):
    """Returns matter(t) -> {'E': (idx, k), 'O': (idx, k)} (k before the ramp) and the centre at tick T."""
    def single(p, k):
        s, i = site(p, N)
        return {s: ((np.array([i[0]]), np.array([i[1]]), np.array([i[2]])), np.array([k]))}

    def merge(*ds):
        out = {}
        for d in ds:
            for s, (idx, k) in d.items():
                if s in out:
                    out[s] = (tuple(np.concatenate([a, b]) for a, b in zip(out[s][0], idx)), np.concatenate([out[s][1], k]))
                else:
                    out[s] = (idx, k)
        return out

    if case == "rest_even":
        return (lambda t: single((0, 0, 0), 0.5)), (0.0, 0.0, 0.0)
    if case == "rest_odd":
        return (lambda t: single((1, 1, 1), 0.5)), (1.0, 1.0, 1.0)
    if case == "rest_pair":
        return (lambda t: merge(single((0, 0, 0), 0.5), single((1, 1, 1), 0.5))), (0.5, 0.5, 0.5)
    if case.startswith("zigzag"):                      # zigzag_0, zigzag_13, zigzag_35
        steps = {"0": [1, -1], "13": [1, 1, -1], "35": [1, 1, 1, 1, -1]}[case.split("_")[1]]
        v = sum(steps) / len(steps)
        xT = pattern_x(T, steps)
        x0 = 2 * int(round(v * T / 4)) - xT            # even start, final x near v T / 2
        pos = lambda t: (x0 + pattern_x(t, steps), t % 2, t % 2)
        mean_off = np.mean([pattern_x(r, steps) - v * r for r in range(len(steps))])
        return (lambda t: single(pos(t), 0.5)), (x0 + v * T + mean_off, 0.5, 0.5)
    if case == "jump_13":
        v = 1 / 3
        xf = 2 * int(round(v * T / 4)); x0 = xf - v * T
        pos = lambda t: (2 * int(round((x0 + v * t) / 2)), 0, 0)
        return (lambda t: single(pos(t), 0.5)), (float(pos(T)[0]), 0.0, 0.0)
    if case.startswith("blob"):                        # blob_0, blob_13, blob_35
        v = {"0": 0.0, "13": 1 / 3, "35": 0.6}[case.split("_")[1]]
        xf = 2 * int(round(v * T / 4)); x0 = xf - v * T
        def m(t):
            b = gauss_blob((x0 + v * t, 0.0, 0.0), 3.0, 1.0, N)
            return {s: (b[s][0], b[s][1]) for s in b}
        return m, (float(xf), 0.0, 0.0)
    raise ValueError(case)


def simulate(case, N, T, t_ramp, tag="", log=False):
    matter, centre = make_case(case, N, T)
    E = np.ones((N, N, N)); Eo = E.copy(); O = np.ones((N, N, N)); Oo = O.copy()
    QA, QB = [], []
    t0 = time.time()
    for t in range(T):                                 # from tick t to tick t + 1
        m = matter(t + 1); a = ramp(t + 1, t_ramp)
        uO = up(O); dE = down(E)
        En = 2 * uO - Eo
        On = 2 * dE - Oo
        qE = qO = 0.0
        if "E" in m:
            idx, k = m["E"]; En[idx] -= 2 * a * k * uO[idx]; qE = float((2 * a * k * uO[idx]).sum())
        if "O" in m:
            idx, k = m["O"]; On[idx] -= 2 * a * k * dE[idx]; qO = float((2 * a * k * dE[idx]).sum())
        # sheet A holds E at even ticks: the update to tick t + 1 on E belongs to A when t + 1 is even
        if (t + 1) % 2 == 0:
            QA.append(qE); QB.append(qO)
        else:
            QA.append(qO); QB.append(qE)
        Eo, E, Oo, O = E, En, O, On
        if log and (t + 1) % 20 == 0:
            print(f"[{tag}] tick {t + 1}  {(time.time() - t0) / (t + 1):.2f} s per tick", flush=True)
    assert T % 2 == 0
    # at tick T: E holds sheet A, O holds sheet B; at tick T - 1: Eo holds sheet B, Oo holds sheet A
    cx = centre[0]
    c0 = 2 * int(round(cx / 2))                        # nearest even site on the axis
    def line(arr):
        return [float(arr[((c0 + 2 * j) // 2) % N, 0, 0]) for j in range(-48, 49)]
    def side(arr):
        return [float(arr[(c0 // 2) % N, j % N, 0]) for j in range(0, 49)]
    from scipy.ndimage import gaussian_filter
    Es = gaussian_filter(E, 1.5, mode="wrap"); Eos = gaussian_filter(Eo, 1.5, mode="wrap")   # sigma = 3 sites
    smooth = dict(axisA_s=line(Es), axisB_prev_s=line(Eos), sideA_s=side(Es), sideB_prev_s=side(Eos))
    res = dict(case=case, N=N, T=T, t_ramp=t_ramp, centre=list(centre), c0=c0, seconds=time.time() - t0, **smooth,
               QA=QA, QB=QB, axisA=line(E), axisB_prev=line(Eo), sideA=side(E), sideB_prev=side(Eo),
               A_min=float(E.min()), A_max=float(E.max()), B_min=float(O.min()), B_max=float(O.max()),
               B_dev=float(max(np.abs(O - 1).max(), np.abs(Eo - 1).max())))
    return res


if __name__ == "__main__":
    case, N, T, t_ramp, tag = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    res = simulate(case, N, T, t_ramp, tag, log=True)
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(res, open(os.path.join(here, f"res_{tag}.json"), "w"), indent=1)
    print(f"[{tag}] {res['seconds']:.0f} s. Q on sheet A, last two ticks {res['QA'][-2]:.6f} {res['QA'][-1]:.6f}; "
          f"sheet B {res['QB'][-2]:.6f} {res['QB'][-1]:.6f}; sheet B deviation from uniform {res['B_dev']:.2e}")
