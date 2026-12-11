"""run2143: shared tables (exact integers), the arms (lattices, thirds, partitions) and the progress writer.

RULE (a PUT-IN, as run 2142's arm B): one E8 root a pixel.  A tick = thirds in a fixed order (BOT-339).  In a third
with direction d the pixels are paired (x, x + d); the pixel at x + d (the actor) acts one way on x (the target):
        (a, b) -> (s_b a, b),   s_b a = a - <a,b> b.
THE RUN'S OWN CHOICES (all put in):
  actor's side : the pixel at x + d_k acts on x (run 2142's 'plus').
  partition    : for each direction a parity functional phi_k (odd on d_k); in tick t the TARGETS of third k are the
                 pixels with phi_k(x) = t mod 2, the actors x + d_k.  So in two ticks every pixel is target once and
                 actor once in every direction used (run 2142 alternated the same way, one direction a tick).
  phi_k        : SQ: the coordinate along the direction (x1 for +-e1, x2 for +-e2), as run 2142.
                 TRI: partition 'A': phi = (x1, x1+x2, x2) for d1, d2, d3 (carried into itself by the turn d1->d2->d3);
                      partition 'B': phi = (x1+x2, x2, x1), the mirror image of 'A' (mirror d2 <-> d3).
                 BCC: 'sigma': the sublattice (corner / centre) for every link (the one choice with the links'
                      full symmetry); variant 'coord': phi_k = m_k, the coordinate along link k in the basis
                      s1, s2, s3 (link 4: the sublattice).
  idle link    : SQ3a: -e2 always; SQ3b: direction number t mod 4 of (+e1, +e2, -e1, -e2); BCC3: link 4;
                 BCC4c: link number t mod 4;  BCC4p: none (four sub-steps a tick).
"""
import sys, os, json, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick

T0 = time.time()
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
PR = R @ C8 @ R.T                                   # <a, b>
INDEX = e8.INDEX
TH = np.array(e8.THETA, dtype=np.int64)
WT = np.array(tick.tick_matrix(), dtype=np.int64)    # the tick W (nine reflections)
WPERM = np.array([INDEX[tuple(int(v) for v in WT @ R[i])] for i in range(240)])
NEG = np.array([INDEX[tuple(-v for v in r)] for r in e8.ROOTS])
LINE = np.minimum(np.arange(240), NEG)               # a chronon = a root with its opposite
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
U2P = R @ C8 @ U2                                    # <a, u2>
G1 = (R @ (TH @ C8))[WPERM]                          # the bit <W a, theta>
REFL = np.zeros((240, 240), dtype=np.int64)          # REFL[b, a] = index of s_b(a)
for _b in range(240):
    _v = R[None, :, :] if False else R - PR[:, _b][:, None] * R[_b][None, :]
    REFL[_b] = [INDEX[tuple(int(x) for x in r)] for r in _v]


def progress(arm, stage, info):
    f = os.path.join(HERE, 'progress.json')
    try:
        P = json.load(open(f))
    except Exception:
        P = {'stages': []}
    P['stages'].append({'arm': arm, 'stage': stage, 'secs': round(time.time() - T0, 1), 'info': info,
                        'at': time.strftime('%H:%M:%S')})
    json.dump(P, open(f, 'w'), indent=1)
    print(f"[{time.time() - T0:6.1f}s] {arm} {stage}: {info}", flush=True)


def save(key, res):
    f = os.path.join(HERE, 'results.json')
    try:
        allr = json.load(open(f))
    except Exception:
        allr = {}
    allr[key] = res
    json.dump(allr, open(f, 'w'), indent=1, default=str)


S3 = 3 ** 0.5


class Arm:
    """a periodic lattice with directions, parity functionals and a schedule of thirds."""

    def __init__(self, name, kind, L, part='A', sched=None, order=None, parmode='tick'):
        self.name, self.kind, self.L, self.part, self.parmode = name, kind, L, part, parmode
        if kind in ('SQ', 'TRI'):
            self.M = L
            x1, x2 = np.indices((L, L))
            self.coords = np.stack([x1.ravel(), x2.ravel()], 1)
            if kind == 'SQ':
                self.dirs = np.array([(1, 0), (0, 1), (-1, 0), (0, -1)])
                c = self.coords
                self.phi = [c[:, 0] % 2, c[:, 1] % 2, c[:, 0] % 2, c[:, 1] % 2]
                self.B = np.eye(2)
            else:
                self.dirs = np.array([(1, 0), (0, 1), (-1, -1)])
                c = self.coords
                if part == 'A':
                    self.phi = [c[:, 0] % 2, (c[:, 0] + c[:, 1]) % 2, c[:, 1] % 2]
                else:
                    self.phi = [(c[:, 0] + c[:, 1]) % 2, c[:, 1] % 2, c[:, 0] % 2]
                self.B = np.array([[1.0, 0.0], [-0.5, S3 / 2]])       # rows: real d1, d2
            self.cell = abs(np.linalg.det(self.B))
        else:                                                         # BCC: doubled coordinates, all even or all odd
            self.M = 2 * L
            g = np.indices((L, L, L)).reshape(3, -1).T
            self.coords = np.concatenate([2 * g, 2 * g + 1])
            self.dirs = np.array([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)])     # 2 s_i (CRY-532)
            c = self.coords
            sig = c[:, 0] % 2
            if part == 'sigma':
                self.phi = [sig, sig, sig, sig]
            else:                                                     # m1 = (x+y)/2, m2 = (x-z)/2, m3 = (y-z)/2
                self.phi = [((c[:, 0] + c[:, 1]) // 2) % 2, ((c[:, 0] - c[:, 2]) // 2) % 2, ((c[:, 1] - c[:, 2]) // 2) % 2, sig]
            self.B = np.eye(3) / 2
            self.cell = 0.5                                           # volume a site (cube side 1)
        self.N = len(self.coords)
        self.D = self.coords.shape[1]
        self.nbr = [self.index(self.coords + d) for d in self.dirs]
        for k, d in enumerate(self.dirs):                             # phi_k is odd on d_k: the pairs partition the lattice
            assert ((self.phi[k] + self.phi[k][self.nbr[k]]) % 2 == 1).all()
        self.sched = sched
        self.order = order
        self._cache = {}
        self.real = self.coords @ self.B if kind != 'BCC' else self.coords / 2.0
        self.rdirs = (self.dirs @ self.B) if kind != 'BCC' else self.dirs / 2.0

    def index(self, c):
        c = np.asarray(c) % self.M
        if self.kind in ('SQ', 'TRI'):
            return c[..., 0] * self.L + c[..., 1]
        L = self.L
        return (c[..., 0] % 2) * L ** 3 + (c[..., 0] // 2) * L * L + (c[..., 1] // 2) * L + c[..., 2] // 2

    def dirs_of_tick(self, t):
        """the directions used in tick t, in order."""
        s = self.sched
        if s == 'fixed':
            return list(self.order)
        if s == 'cycle':                                              # the idle direction is number t mod 4
            return [k for k in range(4) if k != t % 4]
        if s == 'cycleR':                                             # variant: the idle direction cycles the other way
            return [k for k in range(4) if k != (-t) % 4]
        if s == 'one':                                                # run 2142: one direction a tick, +e1, +e2
            return [(t % 2)]
        raise ValueError(s)

    def parity(self, t):
        return (t // 2) % 2 if self.sched == 'one' else t % 2

    def thirds(self, t):
        key = t % self.period
        if key not in self._cache:
            out = []
            for k in self.dirs_of_tick(t):
                if self.parmode == 'use':                             # variant: the parity flips each time direction k is used
                    p = sum(1 for u in range(key) if k in self.dirs_of_tick(u)) % 2
                else:
                    p = self.parity(t)
                tg = np.nonzero(self.phi[k] == p)[0]
                out.append((tg, self.nbr[k][tg], k))
            self._cache[key] = out
        return self._cache[key]

    @property
    def period(self):
        return {'fixed': 2, 'cycle': 4, 'cycleR': 4, 'one': 4}[self.sched] * (2 if self.parmode == 'use' and self.sched != 'fixed' else 1)

    def tick(self, S, t, table=REFL):
        """one tick on root indices; S is modified in place (last axis = sites)."""
        for tg, ac, k in self.thirds(t):
            S[..., tg] = table[S[..., ac], S[..., tg]]
        return S

    def untick(self, S, t, table=REFL):
        for tg, ac, k in reversed(self.thirds(t)):
            S[..., tg] = table[S[..., ac], S[..., tg]]
        return S

    def tick3(self, X, t):
        """the reduced rule over F_3: x <- -(x + h) mod 3."""
        for tg, ac, k in self.thirds(t):
            X[..., tg] = (-(X[..., tg] + X[..., ac])) % 3
        return X

    def reach(self, Rb, t):
        """causal set: a site is reached if it is the target of a reached actor (or was reached)."""
        for tg, ac, k in self.thirds(t):
            Rb[..., tg] |= Rb[..., ac]
        return Rb

    def rel(self, src):
        """signed displacement (minimal image, lattice coordinates) of every site from site src."""
        M = self.M
        return (self.coords - self.coords[src] + M // 2) % M - M // 2

    def relreal(self, src):
        d = self.rel(src)
        return d @ self.B if self.kind != 'BCC' else d / 2.0

    def translate(self, j):
        """index array: site i -> the site at coords[i] + coords[j]."""
        return self.index(self.coords + self.coords[j])


def make(armname, L):
    """the arms of the run."""
    if armname == 'Q2':     return Arm('Q2', 'SQ', L, sched='one')                       # run 2142's 'plus' (one direction a tick)
    if armname == 'SQ3a':   return Arm('SQ3a', 'SQ', L, sched='fixed', order=(0, 1, 2))  # +e1, +e2, -e1; -e2 never
    if armname == 'SQ3b':   return Arm('SQ3b', 'SQ', L, sched='cycle')
    if armname == 'TRI123': return Arm('TRI123', 'TRI', L, part='A', sched='fixed', order=(0, 1, 2))
    if armname == 'TRI132': return Arm('TRI132', 'TRI', L, part='A', sched='fixed', order=(0, 2, 1))
    if armname == 'TRI123B': return Arm('TRI123B', 'TRI', L, part='B', sched='fixed', order=(0, 1, 2))
    if armname == 'TRI132B': return Arm('TRI132B', 'TRI', L, part='B', sched='fixed', order=(0, 2, 1))
    if armname == 'BCC3':   return Arm('BCC3', 'BCC', L, part='sigma', sched='fixed', order=(0, 1, 2))
    if armname == 'BCC3m':  return Arm('BCC3m', 'BCC', L, part='coord', sched='fixed', order=(0, 1, 2))
    if armname == 'BCC4c':  return Arm('BCC4c', 'BCC', L, part='sigma', sched='cycle')
    if armname == 'BCC4cm': return Arm('BCC4cm', 'BCC', L, part='coord', sched='cycle')
    if armname == 'BCC4p':  return Arm('BCC4p', 'BCC', L, part='sigma', sched='fixed', order=(0, 1, 2, 3))
    if armname == 'BCC4pm': return Arm('BCC4pm', 'BCC', L, part='coord', sched='fixed', order=(0, 1, 2, 3))
    if armname == 'SQ3bu':  return Arm('SQ3bu', 'SQ', L, sched='cycle', parmode='use')      # variants of SQ3b / BCC4c (carrier search only)
    if armname == 'SQ3br':  return Arm('SQ3br', 'SQ', L, sched='cycleR')
    if armname == 'BCC4cu': return Arm('BCC4cu', 'BCC', L, part='sigma', sched='cycle', parmode='use')
    raise ValueError(armname)


ARMS2D = ['Q2', 'SQ3a', 'SQ3b', 'TRI123', 'TRI132', 'TRI123B', 'TRI132B']
ARMS3D = ['BCC3', 'BCC3m', 'BCC4c', 'BCC4cm', 'BCC4p', 'BCC4pm']
SIZES = {'SQ': (16, 32, 64), 'TRI': (16, 32, 64), 'BCC': (8, 12, 16)}


def null3(A):
    """basis (columns) of the null space over F_3 of an integer matrix (rows x cols), cols small."""
    A = np.array(A, dtype=np.int16) % 3
    rows, cols = A.shape
    r = 0; piv = []
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        if p != r:
            A[[r, p]] = A[[p, r]]
        if A[r, c] == 2:
            A[r] = (2 * A[r]) % 3
        f = A[:, c].copy(); f[r] = 0
        A = (A - np.outer(f, A[r])) % 3
        piv.append(c); r += 1
    free = [c for c in range(cols) if c not in piv]
    K = np.zeros((cols, len(free)), dtype=np.int16)
    for i, fc in enumerate(free):
        K[fc, i] = 1
        for j, pc in enumerate(piv):
            K[pc, i] = (-A[j, fc]) % 3
    return K


def rank3(A):
    """rank over F_3 of an integer matrix (rows x cols), cols small."""
    A = np.array(A, dtype=np.int16) % 3
    r = 0
    rows, cols = A.shape
    for c in range(cols):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        if p != r:
            A[[r, p]] = A[[p, r]]
        if A[r, c] == 2:
            A[r] = (2 * A[r]) % 3
        f = A[:, c].copy(); f[r] = 0
        A = (A - np.outer(f, A[r])) % 3
        r += 1
        if r == rows:
            break
    return r
