"""Run 935 walker engine: the pre-registered checkerboard walker on BCC (see lab_notes.md).

Each global step: s += N(U(x)); on an own tick (s >= 1): s -= 1, flip, then p += 1/L(U(x)); hop when p >= 1.
mode: 'A'  = clock + ruler (the rule),
      'Ap' = clock only (A', ruler removed: p += 1),
      'C'  = control, U == 0 (same coins: CRN).
flip: 'F1' = each component flips independently with prob m per own tick,
      'F2' = with prob m per own tick, d is redrawn uniformly from the 8 hops.
Coins are a hash of (coin id, own-tick index, component), so field and control runs share them.
"""
import numpy as np

M64 = np.uint64(0xFFFFFFFFFFFFFFFF)


def splitmix(z):
    z = z + np.uint64(0x9E3779B97F4A7C15)
    z = (z ^ (z >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
    z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
    return z ^ (z >> np.uint64(31))


def coin(cid, k, comp, seed):
    key = (cid.astype(np.uint64) << np.uint64(32)) ^ (k.astype(np.uint64) * np.uint64(8) + np.uint64(comp)) \
        ^ (np.uint64(seed) << np.uint64(56))
    return (splitmix(key) >> np.uint64(11)).astype(np.float64) * (1.0 / 9007199254740992.0)


class Walkers:
    def __init__(self, field, x0, d0, s0, p0, cid, m, mode="A", flip="F1", seed=935):
        self.f = field
        self.x = np.array(x0, dtype=np.int64)
        self.d = np.array(d0, dtype=np.int64)
        self.s = np.array(s0, dtype=np.float64)
        self.p = np.array(p0, dtype=np.float64)
        self.cid = np.array(cid, dtype=np.int64)
        self.k = np.zeros(len(self.x), dtype=np.int64)       # own ticks so far
        self.hops = np.zeros(len(self.x), dtype=np.int64)
        self.m, self.mode, self.flip, self.seed = m, mode, flip, seed
        self.t = 0
        # last tick bookkeeping (for sub-step arrival times)
        self.last_sex = np.zeros(len(self.x))
        self.last_pex = np.zeros(len(self.x))
        self.last_rate = np.ones(len(self.x))

    def pos(self):
        """Continuous position: site plus ruler progress along the current direction."""
        return self.x + self.p[:, None] * self.d

    def step(self):
        self.t += 1
        if self.mode == "C":
            Nn = np.ones(len(self.x)); invL = np.ones(len(self.x))
        else:
            U = self.f.U(self.x)
            Nn = self.f.N(U)
            invL = 1.0 / self.f.L(U) if self.mode == "A" else np.ones(len(self.x))
        self.s += Nn
        tick = self.s >= 1.0
        self.s[tick] -= 1.0
        idx = np.nonzero(tick)[0]
        if self.m > 0 and len(idx):
            kk = self.k[idx]; cc = self.cid[idx]
            if self.flip == "F1":
                for c in range(3):
                    fl = coin(cc, kk, c, self.seed) < self.m
                    self.d[idx[fl], c] *= -1
            else:
                fl = coin(cc, kk, 3, self.seed) < self.m
                j = idx[fl]
                if len(j):
                    for c in range(3):
                        b = coin(cc[fl], kk[fl], 4 + c, self.seed) < 0.5
                        self.d[j, c] = np.where(b, 1, -1)
        self.k[idx] += 1
        self.p[idx] += invL[idx]
        mv = idx[self.p[idx] >= 1.0]
        self.p[mv] -= 1.0
        self.x[mv] += self.d[mv]
        self.hops[mv] += 1
        self.last_sex[mv] = self.s[mv]
        self.last_pex[mv] = self.p[mv]
        self.last_rate[mv] = (invL * Nn)[mv]
        self.last_N = Nn
        return mv


def bcc_round(v):
    """Nearest BCC site (all-even or all-odd) to a real vector."""
    v = np.asarray(v, dtype=np.float64)
    e = 2 * np.round(v / 2)
    o = 2 * np.round((v - 1) / 2) + 1
    return (e if ((e - v) ** 2).sum() <= ((o - v) ** 2).sum() else o).astype(np.int64)


HOPS = np.array([[a, b, c] for a in (1, -1) for b in (1, -1) for c in (1, -1)], dtype=np.int64)
