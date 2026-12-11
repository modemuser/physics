"""run1638 item 5b / gamma=0: exact real-space coherent walk (3D, BCC) from an incoherent unit source at the origin (link-mixed, one unit a tick injected, summed over initial links 1/8 each).
Cumulative density F(x,t) = sum_{s<=t} n(x,s) = what a constant sink (marks only at the body, coherent elsewhere) sets up as the deficit field (linear response, prescribed sink). Strict front check."""
import sys, json, time; sys.path.insert(0,'<local-path>')
import numpy as np
from lib import S8, S_STEPS, REV
T = int(sys.argv[1]) if len(sys.argv) > 1 else 40
W = 2 * T + 1
# physical position of each site
g = np.arange(-T, T + 1)
N1, N2, N3 = np.meshgrid(g, g, g, indexing='ij')
X = (N1 + N2 - N3) / 2; Y = (N1 - N2 + N3) / 2; Z = (-N1 + N2 + N3) / 2
Rr = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
rb = np.floor(Rr * 2).astype(int)            # bins of 0.5 cubes
nb = rb.max() + 1
cnt = np.bincount(rb.ravel(), minlength=nb)
def step(psi):
    sc = psi @ S8                               # S8 symmetric: scatter links at each place
    new = np.zeros_like(psi)
    for l in range(8):
        s = S_STEPS[l].astype(int)
        # walker leaving along l from x goes to x+s and arrives on rev(l)
        sl = tuple(slice(max(0, si), W + min(0, si)) for si in s)
        dl = tuple(slice(max(0, -si), W + min(0, -si)) for si in s)
        new[dl + (REV[l],)] = sc[sl + (l,)] if False else new[dl + (REV[l],)]
    return new
def step2(psi):
    sc = psi @ S8
    new = np.zeros_like(psi)
    for l in range(8):
        s = S_STEPS[l].astype(int)
        src = tuple(slice(max(0, -si), W - max(0, si)) for si in s)    # x with x+s inside
        dst = tuple(slice(max(0, si), W - max(0, -si)) for si in s)
        new[dst + (REV[l],)] = sc[src + (l,)]
    return new
F = np.zeros((T + 1, nb)); Gt = np.zeros((T + 1, nb))
cum = np.zeros((W, W, W))
dens = np.zeros((T + 1, W, W, W), dtype=np.float32) if T <= 30 else None
t0 = time.time()
Gsum = np.zeros((T + 1, W, W, W), dtype=np.float32)
for m in range(8):
    psi = np.zeros((W, W, W, 8), complex); psi[T, T, T, m] = 1
    Gsum[0] += (np.abs(psi) ** 2).sum(-1) / 8
    for t in range(1, T + 1):
        psi = step2(psi)
        Gsum[t] += ((np.abs(psi) ** 2).sum(-1) / 8).astype(np.float32)
print('prop done', time.time() - t0)
tot = Gsum.reshape(T + 1, -1).sum(1); print('norm', tot[:3], tot[-1])
cum = np.cumsum(Gsum, 0)
for t in range(T + 1):
    F[t] = np.bincount(rb.ravel(), weights=cum[t].ravel(), minlength=nb) / np.maximum(cnt, 1)
    Gt[t] = np.bincount(rb.ravel(), weights=Gsum[t].ravel(), minlength=nb) / np.maximum(cnt, 1)
rc = (np.arange(nb) + 0.5) / 2
# mass-of-front check: any density beyond r = t/2 ?
front = [float(Gsum[t][Rr > t / 2 + 1e-9].sum()) for t in range(T + 1)]
# also with the sinc: use the axis
res = dict(T=T, rc=rc.tolist(), F=F.tolist(), G=Gt.tolist(), front_leak=max(front), cnt=cnt.tolist())
json.dump(res, open('<local-path>', 'w'))
for r in (2, 3, 4, 6, 8, 10):
    ib = int(r * 2)
    print('r', r, 'F(t=T)', F[T, ib], 'r^2F', r * r * F[T, ib], 'rF', r * F[T, ib], 'first t F>1e-3 F(T):', int(np.argmax(F[:, ib] > 1e-3 * F[T, ib])), 'half t', int(np.argmax(F[:, ib] > .5 * F[T, ib])))
