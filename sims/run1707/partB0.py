"""run 1707 part B0: the 30 links = T-orbit of theta, tower's T. Chain, spectra of the two walks (exploration)."""
import sys, json, math
sys.path.insert(0, "<local-path>")
from lib import *
np.set_printoptions(precision=5, suppress=True, linewidth=170)
C = np.array(C8, dtype=float); Ln = np.linalg.cholesky(C)
Fm, Gm, T8 = bip(C8); c = sp.Matrix(T8)
TH = tuple(e8.THETA)
orb = []; v = sp.Matrix(list(TH))
for k in range(30): orb.append(tuple(int(x) for x in v)); v = c*v
print("T=G F, F = nodes 2,3,5,7; orbit of theta; positions of +-simple roots:")
for k, r in enumerate(orb):
    for a in range(8):
        s = tuple(int(i == a) for i in range(8))
        if r == s: print("  c^%d theta = +alpha_%d" % (k, a+1))
        if r == tuple(-x for x in s): print("  c^%d theta = -alpha_%d" % (k, a+1))
print("chain k=0..8 (coefficients, height):")
for k in range(9): print("  ", k, orb[k], sum(orb[k]))
print("T theta = theta - alpha_8 ?", orb[1] == tuple(t-(1 if i==7 else 0) for i, t in enumerate(TH)))
Xe = lambda r: Ln.T @ np.array(r, dtype=float)
rho = np.array([Xe(r) for r in orb])            # 30 x 8 Euclid
M = rho.T @ rho
w = np.linalg.eigvalsh(M); print("eig M:", w)
N = 30
s = np.ones(N)/math.sqrt(N); Gc = 2*np.outer(s, s) - np.eye(N)
Sh = np.roll(np.eye(N), 1, axis=0)      # S e_k = e_{k+1}
P15 = np.roll(np.eye(N), 15, axis=0)
def D(xi): return np.diag(np.exp(1j*(rho @ xi)))
def phases(U): return np.sort(np.angle(np.linalg.eigvals(U))/(2*np.pi))
rng = np.random.default_rng(1)
xi = rng.normal(size=8)*0.3
for name, mk in (("W1 flip (T^15)", lambda x: Gc@P15@D(x)), ("W2 tick (T)", lambda x: Gc@Sh@D(x))):
    print(name)
    for sc in (0.0, 0.1, 0.2):
        ph = phases(mk(sc*xi/np.linalg.norm(xi)*3))
        print("  scale", sc, "phases (turns):", np.round(ph, 4))
    mu = math.acos(np.mean(np.cos(rho @ (0.2*xi/np.linalg.norm(xi)*3))))/(2*np.pi)
    print("  mean-cos prediction +-mu/2pi at scale .2:", round(mu, 5))
