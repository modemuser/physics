"""Run 1229. The tick as a graph of events of two: rounds, single turns, travel in thirds.  See lab_notes.md."""
import sys, numpy as np, itertools
sys.path.insert(0, 'sims/run1224'); from netlib import *
r2 = np.sqrt(2.0)
class Graph(Net):
    """A net whose places have 2^n links. The tick is built of events of two only:
    a round = every pair of wires that differ in one sign meets: (sum, difference)/sqrt 2;
    then a turn on every single wire; then rounds again; then travel."""
    def wire_up(self, label):
        # label(e) = the signs (0 plus, 1 minus) of the neighbour that the amount on link e arrives from
        n = int(round(np.log2(self.q[0]))); self.n = n
        lab = np.array([label(e) for e in range(len(self.src))]); code = (lab * (2 ** np.arange(n)[::-1])).sum(1)
        self.slot = self.dst * 2 ** n + code                       # wire number at the place of arrival
        assert len(np.unique(self.slot)) == len(self.src)
        self.back = np.argsort(self.slot)                          # link of each wire
    def rounds(self, B, events):
        for k in range(self.n):                                    # one round: a layer of events of two
            B = np.moveaxis(B, k + 1, 0); B = np.stack([B[0] + B[1], B[0] - B[1]]) / r2; B = np.moveaxis(B, 0, k + 1)
            events[0] += B.size // 2
        return B
    def turns(self, B, th):
        e = np.exp(1j * th).reshape((-1,) + (1,) * self.n); B = -e * B          # each difference: turned forward, flipped
        B[(slice(None),) + (0,) * self.n] *= -np.conj(e.reshape(-1)) ** 2       # the sum: turned back
        return B
    def step_body(self, f, th, events=[0]):
        B = f[self.back].reshape((self.P,) + (2,) * self.n)        # what arrives at each place, by signs
        B = self.rounds(self.turns(self.rounds(B, events), th), events)
        out = B.reshape(-1)[self.slot]                             # out[e]: sent out from dst(e) back along link e
        return out[self.rev]                                       # travel: it is what arrives on the reversed link
class Thirds:
    """Eight links, all whole-number points of a box.  The second rounds are taken one at a time,
    each followed by one step along its own axis: amounts pass through points between the places."""
    def __init__(self, net, L):
        self.net, self.L = net, int(L); p = net.pos.astype(int)
        s = np.round(net.pos[net.src] - net.pos[net.dst]); s -= L * np.round(s / L)
        self.ix = (tuple(((1 - s[:, k]) // 2).astype(int) for k in range(3)) + tuple(p[net.dst][:, k] for k in range(3)))
        self.place = tuple(p[:, k] for k in range(3))
    def step_body(self, f, th):
        L = self.L; B = np.zeros((2, 2, 2, L, L, L), complex); B[self.ix] = f
        T = np.zeros((L, L, L)); T[self.place] = th; e = np.exp(1j * T)
        for k in range(3):                                         # rounds at the place
            B = np.moveaxis(B, k, 0); B = np.stack([B[0] + B[1], B[0] - B[1]]) / r2; B = np.moveaxis(B, 0, k)
        B = -e * B; B[0, 0, 0] *= -np.conj(e) ** 2                 # single turns
        for k in range(3):                                         # a third: the round for sign k, one step along axis k
            B = np.moveaxis(B, k, 0); B = np.stack([B[0] + B[1], B[0] - B[1]]) / r2
            B = np.stack([np.roll(B[1], -1, axis=k + 2), np.roll(B[0], 1, axis=k + 2)])   # minus goes back and arrives as plus
            B = np.moveaxis(B, 0, k)
            if k < 2: self.between = float((np.abs(B[self.ix]) ** 2).sum() / (np.abs(B) ** 2).sum())
        self.left = float(1 - (np.abs(B[self.ix]) ** 2).sum() / (np.abs(B) ** 2).sum())
        return B[self.ix]
exec(open('sims/run1228/run.py').read().split("def tests")[0].split("from netlib import *")[1])     # the nets of run 1228
def build(net4, graph=False):
    pos, L, src, dst = net4; step = pos[dst] - pos[src]; step -= L * np.round(step / L); c = np.sqrt((step[:, 0] ** 2).mean())
    net = (Graph if graph else Net)(pos, L, src, dst, c)
    if graph:
        s = -step                                                  # from the place of arrival to where it came from
        if net.q[0] == 8: net.wire_up(lambda e: ((1 - s[e]) // 2).astype(int))
        else:                                                       # four links: two signs name the line; x = s1, y = s2, z = s1*s2 up to the kind of place
            def lab(e):
                v = s[e] * (1 if (s[e].prod() > 0) else -1); return np.array([(1 - v[0]) // 2, (1 - v[1]) // 2], int)
            net.wire_up(lab)
    return net
def tests(name, plain, other, w=5.0, r0=16.0, m=1.0):
    net = plain; L = net.L; c = net.c; mid = np.array([L / 2] * 3); h = net.nearest(mid); hp = net.pos[h]; d = net.rel(hp); r = np.sqrt((d ** 2).sum(1))
    print(f"\n{name}"); worst = 0.0
    def both(f, g, th):
        f = plain.step_body(f, th); g = other.step_body(g, th); return f, g, np.abs(f - g).max() / np.abs(f).max()
    # a wave
    f = (np.exp(-r ** 2 / (2 * 3.0 ** 2))[net.src] / 2).astype(complex); g = f.copy(); T = int(0.3 * L / c); z = np.zeros(net.P)
    for t in range(T): f, g, dd = both(f, g, z); worst = max(worst, dd)
    rd = lambda f: (lambda e: (e * (d ** 4).sum(1)).sum() / (e * r ** 4).sum())(np.bincount(net.dst, weights=np.abs(f) ** 2, minlength=net.P))
    print(f"   wave after {T} ticks: roundness plain rule {rd(f):.4f}, graph {rd(g):.4f};  largest difference of any amount on any link {worst:.1e}")
    # a fall in a heavy body's laid-down field
    s = np.zeros(net.P); s[h] = 1.0; u1, _ = net.rest_field(s); S = 0.012 / u1[np.abs(r - r0) < 0.7].mean(); u = S * u1; th = m * clock(u)
    f = net.packet(hp + np.array([r0, 0, 0]), w); g = f.copy(); Tf = int(60 / c); worst = 0.0; x0 = (net.density(f)[:, None] * d).sum(0)
    for t in range(Tf): f, g, dd = both(f, g, th); worst = max(worst, dd)
    xf, xg = (net.density(f)[:, None] * d).sum(0), (net.density(g)[:, None] * d).sum(0)
    print(f"   fall, {Tf} ticks: fell by {x0[0] - xf[0]:.6f} (plain rule), {x0[0] - xg[0]:.6f} (graph);  largest difference {worst:.1e}")
    # a lone body with its own field in time
    def lone(nn):
        f = net.packet(hp, w); rho = net.density(f); s = S * rho; u, c0 = net.rest_field(s); up = u.copy(); x0 = (rho[:, None] * d).sum(0)
        for t in range(Tf):
            f = nn.step_body(f, m * clock(u)); rho = net.density(f); s = S * rho; c0 = (net.q * s).sum() / net.q.sum()
            u, up = 2 * net.mean_nb(u) - up + 2 * (s - c0), u
        return np.linalg.norm((rho[:, None] * d).sum(0) - x0), f
    a, fa = lone(plain); b, fb = lone(other)
    print(f"   lone body with its own field, {Tf} ticks: moved {a:.6f} (plain rule), {b:.6f} (graph);  difference at the end {np.abs(fa - fb).max() / np.abs(fa).max():.1e}")
Lb = int(sys.argv[1]) if len(sys.argv) > 1 else 56
n8 = eight(Lb); p8 = build(n8); g8 = build(n8, True); t8 = Thirds(p8, Lb)
ev = [0]; f = p8.packet(p8.pos[0], 3.0); g8.step_body(f, np.zeros(p8.P), ev)
print(f"eight links, box {Lb}: {p8.P} places; one tick is {ev[0]} events of two in, two out ({ev[0] / p8.P:.0f} a place) and {8 * p8.P} single turns")
tests('eight links, rounds and turns at the place', p8, g8)
tests('eight links, travel in thirds through the points between', p8, t8)
print(f"   in thirds: after the first and second third all of it is between places: share on places after the second third {t8.between:.1e}; share off the places after the third third {t8.left:.1e}")
n4 = four(Lb); p4 = build(n4); g4 = build(n4, True)
tests('four links (diamond), rounds and turns at the place', p4, g4)
