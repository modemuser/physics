"""Run 1780 part B(ii) continued: Koide both, COMPLEX side amounts (on down; and on both), least squares in floats
(numpy/scipy; exploration), then polished with mpmath where it converges. Also the quark fits with whole weighting.
Targets |V_us|, |V_cb|, |V_ub| (guide, memory) and J. Output complexB_output.txt."""
import numpy as np, sys
from scipy.optimize import least_squares
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)
w = np.exp(2j*np.pi/3)
P = np.zeros((3, 3)); 
for i in range(3): P[(i+1) % 3, i] = 1
def table(A, d, z, whole=False):
    u = np.exp(1j*d); s = A/2; c = np.sqrt(1 - s*s); M = np.zeros((3, 3), complex)
    for b in range(3):
        i, j, k = b, (b+1) % 3, (b+2) % 3
        E = lambda p, q: np.eye(3)[:, [p]] @ np.eye(3)[[q], :]
        hop = s*(np.conj(u)*z[b]*E(i, j) + u*np.conj(z[b])*E(j, i))
        h = z[b].real if whole else 1
        M += h*(c*(E(i, i) - E(j, j)) + E(k, k)) + hop
    return M
def lb(M):
    ev, U = np.linalg.eigh(M @ M.conj().T); return U, np.sqrt(np.abs(ev))
def mix(Mu, Md):
    Uu, su = lb(Mu); Ud, sd = lb(Md); V = Uu.conj().T @ Ud
    J = np.imag(V[0, 1]*V[1, 2]*np.conj(V[0, 2])*np.conj(V[1, 1]))
    return abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), J, su, sd
G = np.array([0.225, 0.041, 0.0037]); GJ = 3.0e-5
KO = (np.sqrt(2), 2/9); QU = (np.sqrt(3.09), 0.0745); QD = (np.sqrt(2.39), 0.110)
def cplx(x):     # mean-free complex amounts from 4 reals
    a1, a2 = x[0] + 1j*x[1], x[2] + 1j*x[3]
    return [a1*w**(-b) + a2*w**(-2*b) for b in range(3)]
def mfr(x): return [x[0]*np.cos(2*np.pi*b/3) + x[1]*np.sin(2*np.pi*b/3) for b in range(3)]
def run(label, build, n, scale, seed):
    rng = np.random.default_rng(seed); sols = []
    for _ in range(60):
        x0 = rng.uniform(-scale, scale, n)
        def res(x):
            Mu, Md = build(x); vus, vcb, vub, J, su, sd = mix(Mu, Md)
            return np.r_[np.log(np.array([vus, vcb, vub]) + 1e-15) - np.log(G), (J - GJ)/GJ*0.1]
        r = least_squares(res, x0)
        if np.max(np.abs(r.fun)) < 1e-6: sols.append(r.x)
    say(f"[{label}] exact hits from 60 starts: {len(sols)}")
    best = None
    for _ in range(1):
        pass
    if not sols:
        # report the best least-squares point
        rng = np.random.default_rng(seed + 1); bestc = None
        for _ in range(60):
            x0 = rng.uniform(-scale, scale, n)
            def res(x):
                Mu, Md = build(x); vus, vcb, vub, J, su, sd = mix(Mu, Md)
                return np.r_[np.log(np.array([vus, vcb, vub]) + 1e-15) - np.log(G)]
            r = least_squares(res, x0)
            if bestc is None or r.cost < bestc.cost: bestc = r
        Mu, Md = build(bestc.x); v = mix(Mu, Md)
        say(f"   no exact hit; best |V| fit (J ignored): {v[0]:.4f} {v[1]:.4f} {v[2]:.5f} J {v[3]:+.2e}")
        return []
    for x in sols[:4]:
        Mu, Md = build(x); v = mix(Mu, Md)
        say(f"   x = {np.round(x, 4)}; |V| = {v[0]:.4f} {v[1]:.4f} {v[2]:.5f} J {v[3]:+.2e};"
            f" down ratios {v[5][0]**2/v[5][2]**2:.3e}, {v[5][1]**2/v[5][2]**2:.3e}; up ratios {v[4][0]**2/v[4][2]**2:.3e}, {v[4][1]**2/v[4][2]**2:.3e}")
    return sols
def koQ(s): return (s**2).sum()/s.sum()**2
M0 = table(*KO, [1, 1, 1]); _, s0 = lb(M0)
say("Koide unperturbed ratios", s0[0]**2/s0[2]**2, s0[1]**2/s0[2]**2, "Q", koQ(s0))
if __name__ == "__main__":
    sols = run("Koide both, complex amounts on down only", lambda x: (M0, table(*KO, [1 + e for e in cplx(x)])), 4, 0.3, 1)
    for x in sols[:4]:
        e = cplx(x); Md = table(*KO, [1 + z for z in e]); _, sd = lb(Md)
        sides = [e[0], e[2], e[1]]
        say(f"   eta_d on (12),(13),(23): |eta| {np.round(np.abs(sides), 4)}, arg/pi {np.round(np.angle(sides)/np.pi, 4)}; Koide Q {koQ(sd):.6f}")
    run("Koide both, complex amounts on up and down", lambda x: (table(*KO, [1 + e for e in cplx(x[:4])]), table(*KO, [1 + e for e in cplx(x[4:])])), 8, 0.3, 2)
    run("quark fits, real amounts, whole weighting", lambda x: (table(*QU, [1 + e for e in mfr(x[:2])], True), table(*QD, [1 + e for e in mfr(x[2:])], True)), 4, 0.4, 3)
    open('<local-path>', 'w').write("\n".join(out) + "\n")
