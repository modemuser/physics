"""Run 951 items 1 and 2.  python heat951.py probe | heat | ticks
Imports run 949's engine unchanged from ../run949; results go to run951/results."""
import os, sys, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run949"))
import walk949, full949, probe949            # noqa: E402

RES = os.path.join(HERE, "results")
os.makedirs(RES, exist_ok=True)


def save(part, obj):
    tmp = os.path.join(RES, part + ".json.tmp%d" % os.getpid())
    json.dump(obj, open(tmp, "w"))
    os.replace(tmp, os.path.join(RES, part + ".json"))


def log(msg):
    print(time.strftime("%H:%M:%S"), msg, flush=True)


class HeatWalk(walk949.Walk):
    """Heat on a separate bit: an event at a cell (or b x b block) leaves the spinor alone and, with
    probability 1/2, gives that cell's (block's) amplitude a phase -1 (random-unitary unravelling of local
    dephasing D[|x><x|] at rate gamma*N(x)). Event probability per global step = (gamma/2)*eps*N, as in 949."""
    BLOCK = 1

    def _leak(self):
        b = self.BLOCK
        if b == 1:
            hit = self.lrng.random(self.shape) < self.pleak
        else:
            nb = tuple(-(-s // b) for s in self.shape)
            pad = [(0, nb[i] * b - self.shape[i]) for i in range(self.dim)]
            pb = np.pad(self.pleak, pad, mode="edge")
            pb = pb.reshape(nb[0], b, nb[1], b).mean(axis=(1, 3)) if self.dim == 2 else pb
            hb = self.lrng.random(nb) < pb
            hit = np.repeat(np.repeat(hb, b, 0), b, 1)[: self.shape[0], : self.shape[1]]
        if hit.any():
            self.psi[:, hit] *= -1
            self.nleak += int(hit.sum())


def heat_fall(gamma, m, block=1, ntraj=16, **kw):
    HeatWalk.BLOCK = block
    orig = full949.Walk
    full949.Walk = HeatWalk
    try:
        r = full949.leak_fall(m=m, gamma=gamma, ntraj=ntraj, **kw)
    finally:
        full949.Walk = orig
    r["kind"] = "heat"; r["block"] = block
    return r


def line(r):
    return (f"  {r.get('kind', 'dir')} b={r.get('block', '-')} gamma={r['gamma']} m={r['m']}: lambda_ray = {r['lam']:.4f} ± "
            f"{r['lam_se']:.4f}; g/gN {r['g_over_gN']:.3f} ± {r['g_over_gN_se']:.3f}; end spread {r['spread_end']:.1f}; "
            f"{r['seconds']:.0f}s")


def probe():
    t0 = time.time()
    r = heat_fall(0.03, 2.0, ntraj=2, K=100_000)
    log("probe heat (2 traj, K=1e5): " + line(r) + f"  [{time.time() - t0:.0f}s]")
    t0 = time.time()
    r = heat_fall(0.03, 2.0, block=4, ntraj=2, K=100_000)
    log("probe heat block 4: " + line(r) + f"  [{time.time() - t0:.0f}s]")
    t0 = time.time()
    r = full949.fall_ticked(0.0125, phase="random")
    f = r["full"]
    log(f"probe ticked eps=0.0125 random: lambda_ray {f['lam']:.4f} ± {f['lam_se']:.4f}  [{time.time() - t0:.0f}s]")


def heat():
    H = []
    for gamma in (0.0, 0.003, 0.03, 0.3):
        for m in (1.0, 2.0):
            r = heat_fall(gamma, m)
            H.append(r); log(line(r)); save("heat", H)
    for b in (4, 8):                                   # exploratory: coarse heat record
        for gamma in (0.03, 0.3):
            r = heat_fall(gamma, 2.0, block=b)
            H.append(r); log(line(r)); save("heat", H)


def ticks():
    R = []
    prev = None
    for phase in ("random", "zero"):
        prev = None
        for eps in (0.1, 0.05, 0.025, 0.0125):
            r = full949.fall_ticked(eps, phase=phase)
            f = r["full"]
            R.append(r); save("ticks", R)
            log(f"  ticked/{phase} eps={eps}: lambda_ray {f['lam']:.4f} ± {f['lam_se']:.4f}; shortfall {1 - f['lam']:.4f}; "
                f"g/gN {f['g_over_gN']:.3f}; edge {r['edge']:.1e}; {r['seconds']:.0f}s")
    # smooth reference at the smallest eps
    r = probe949.fall2(a=48, m=2.0, w=4, eps=0.0125, modes=("full", "free"), nray=6000, half=None)
    r["ticked"] = False
    R.append(r); save("ticks", R)
    log(f"  smooth eps=0.0125: lambda_ray {r['full']['lam']:.4f} ± {r['full']['lam_se']:.4f}")


if __name__ == "__main__":
    {"probe": probe, "heat": heat, "ticks": ticks}[sys.argv[1]]()
