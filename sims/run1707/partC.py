"""run 1707 part C: walk bands (B) and the quarter turn / preferred phase tests (C). Floating point (numpy) except where marked exact."""
import sys, math, json, itertools
exec(open("<local-path>").read().split("rng = np.random")[0].replace("print(", "(lambda *a, **k: None)("))
exec(open("<local-path>").read().split("def bands")[0].split("# Coxeter planes")[1].join(["# Coxeter planes", ""]) if False else "")
RES = {}
Ce = Ln.T @ np.array(T8, dtype=float) @ np.linalg.inv(Ln.T)
ev, V = np.linalg.eig(Ce)
EXPO = (1, 7, 11, 13)
vs = {}
for m in EXPO:
    k = int(np.argmin(abs(ev - np.exp(2j*np.pi*m/30)))); v = V[:, k]; vs[m] = v/np.linalg.norm(v)
def Cpow(t, eps=None):
    """continuous power c^t acting plane by plane; eps: optional signs to force angles eps_j*pi/2 (ignored if None)."""
    out = np.zeros((8, 8))
    for i, m in enumerate(EXPO):
        ang = 2*np.pi*m*t/30 if eps is None else eps[i]*np.pi/2
        P = 2*np.real(np.outer(vs[m], vs[m].conj()) * np.exp(1j*ang))
        out += P
    return out
c1 = Cpow(1); print("c^1 from planes equals Ce:", np.allclose(c1, Ce))
# ---------- B: facts
gj = {m: 15*np.linalg.norm(np.array([vs[m].conj() @ rho[0]]))**2*2 for m in EXPO}   # |z|^2 = |P rho|^2 = 2|v^dag rho|^2
Rj = {m: math.sqrt(2)*abs(vs[m].conj() @ rho[0]) for m in EXPO}
gj = {m: 15*Rj[m]**2 for m in EXPO}
w, Vc = np.linalg.eigh(C); pf = np.abs(Vc[:, 0])
print("g_j:", gj, " eig M:", np.unique(np.round(np.linalg.eigvalsh(M), 6)))
print("60 PF_a^2 by node:", {a+1: round(60*pf[a]**2, 6) for a in range(8)})
RES["g_j"] = gj; RES["R_j"] = Rj
Gp = np.eye(8)+M
print("pocket step length^2 |rho_0|^2_G =", rho[0]@Gp@rho[0], "  |rho_1|^2_G:", rho[1]@Gp@rho[1], " (exact: 2 + sum_l <rho_0,rho_l>^2, integers)")
ips = [int(sum(a*b for a, b in zip(orb[0], [sum(C8[i][j]*orb[l][j] for j in range(8)) for i in range(8)]))) for l in range(30)]
print("integer inner products <theta, c^l theta>, l=0..29:", ips, " sum squares:", sum(x*x for x in ips), "-> |rho|^2_G =", 2+sum(x*x for x in ips))
RES["ips"] = ips
cos_step_G = (rho[0]@Gp@rho[1])/(rho[0]@Gp@rho[0]); print("pocket-metric cos(angle between link 0 and link 1) =", cos_step_G, " angle rad", math.acos(cos_step_G), " Euclid cos", rho[0]@rho[1]/2, "angle", math.acos(rho[0]@rho[1]/2))
# W1: flip-flop with T^15
N = 30; s = np.ones(N)/math.sqrt(N); Gc = 2*np.outer(s, s)-np.eye(N)
Sh = np.roll(np.eye(N), 1, axis=0); P15 = np.roll(np.eye(N), 15, axis=0)
Dm = lambda x: np.diag(np.exp(1j*(rho @ x)))
U1 = lambda x: Gc@P15@Dm(x); U2 = lambda x: Gc@Sh@Dm(x)
rng = np.random.default_rng(7)
xi = rng.normal(size=8); xi *= 0.5/np.linalg.norm(xi)
e1 = np.linalg.eigvals(U1(xi)); ph1 = np.angle(e1)
mu = math.acos(np.mean(np.cos(rho @ xi)))
flat = sum(1 for p in ph1 if min(abs(p), abs(abs(p)-np.pi)) < 1e-9)
disp = sorted(p for p in ph1 if min(abs(p), abs(abs(p)-np.pi)) >= 1e-9)
print("W1: flat bands (phase 0 or pi) =", flat, " dispersive phases", disp, " mean-cos mu =", mu)
RES["W1"] = dict(flat=int(flat), dispersive=[float(x) for x in disp], mu=mu)
# W1 cone (small xi): mu^2 = xi^T M xi / 30 ; speeds^2 per plane = g_j/30 = 2 PF^2
print("W1 cone: v_j^2 = g_j/30:", {m: gj[m]/30 for m in EXPO}, "  = 2 PF_a^2:", {a+1: round(2*pf[a]**2, 6) for a in (3, 1, 0, 6)})
print("   in the pocket metric (xi norm^2 = |xi_j|^2/(1+g_j)): v_j^2 = g_j(1+g_j)/30:", {m: gj[m]*(1+gj[m])/30 for m in EXPO})
# W2: tick walk. kappa_j formula
u = {}
for m in EXPO:
    a = vs[m].real/np.linalg.norm(vs[m].real); u[m] = a
b0 = np.sort(np.angle(np.linalg.eigvals(U2(np.zeros(8)))))
def shifts(x):
    b = np.sort(np.angle(np.linalg.eigvals(U2(x))))
    return np.array([(b[i]-b0[i]+np.pi) % (2*np.pi)-np.pi for i in range(N)])
kap = {}
print("W2 (tick hop): bands at xi=0 are -exp(2 pi i n/30): phases", np.round(b0/(2*np.pi/30)).astype(int).tolist(), "(units 2pi/30)")
for m in EXPO:
    lam = 0.01
    d = shifts(lam*u[m])
    i = int(np.argmax(np.abs(d)))
    kobs = abs(d[i])/lam**2
    kth = Rj[m]**2/(4*math.sin(2*math.pi*m/30)); kpf = None
    kap[m] = dict(band_index=int(round(b0[i]/(2*np.pi/30))), kappa_numeric=kobs, kappa_formula=kth)
    print("  plane m=%2d: dispersive band at %+d (units 2pi/30 = pi -/+ 2 pi m/30), shift = -/+ kappa |xi|^2, kappa numeric %.6f, R^2/(4 sin(2 pi m/30)) = %.6f, rel diff %.1e" % (m, kap[m]['band_index'], kobs, kth, abs(kobs-kth)/kth))
RES["W2_kappa"] = kap
pfm = {1: 3, 7: 1, 11: 0, 13: 6}
print("  kappa_j = PF_a^2 / sin(2 pi m_j/30) with a = 4,2,1,7 :", {m: pf[pfm[m]]**2/math.sin(2*math.pi*m/30) for m in EXPO})
# order of dispersion of every band: fit exponent from lam=0.04 and 0.08 along a generic xi
xg = rng.normal(size=8); xg /= np.linalg.norm(xg)
d1 = np.abs(shifts(0.04*xg)); d2 = np.abs(shifts(0.08*xg))
order = []
for i in range(N):
    if d2[i] < 1e-12: order.append(None)
    else: order.append(round(math.log(d2[i]/max(d1[i], 1e-300), 2), 2))
print("  per-band exponent p in shift ~ |xi|^p (generic xi), band index in units of 2pi/30:")
print("   ", [(int(round(b0[i]/(2*np.pi/30))), order[i]) for i in range(N)])
nq = sum(1 for o in order if o is not None and abs(o-2) < 0.3); nf = sum(1 for o in order if o is None)
print("  bands with quadratic (p~2) dispersion:", nq, " bands with shift < 1e-12 (frozen to numerical zero):", nf)
RES["W2_orders"] = {"n_quadratic": nq, "n_frozen": nf, "orders": [(int(round(b0[i]/(2*np.pi/30))), order[i]) for i in range(N)]}
# ---------- C(i): quarter turn
print("\nC(i) quarter turn")
sgn = [(1, -1, -1, 1)]
J = Cpow(7.5)
print("J = c^{15/2}: J^2 = -1:", np.allclose(J@J, -np.eye(8)), " commutes with c:", np.allclose(J@Ce, Ce@J), " preserves 1+M:", np.allclose(J.T@Gp@J, Gp), " orthogonal:", np.allclose(J.T@J, np.eye(8)))
# does J map the orbit / roots to roots?
Rall = np.array([Xe(r) for r in RO])
def isroot(x): return np.min(np.linalg.norm(Rall-x, axis=1)) < 1e-8
print("   J rho_0 a root of E8?", isroot(J@rho[0]), "  fraction of the 240 roots sent to roots by J:", np.mean([isroot(J@x) for x in Rall]))
# centralizer of c among isometries sending roots to roots (g_r determined by g theta = r)
cnt = 0; orbit_hits = 0
zt = {m: vs[m].conj() @ rho[0] for m in EXPO}
for r in RO:
    x = Xe(r); mus = {m: (vs[m].conj() @ x)/zt[m] for m in EXPO}
    if any(abs(abs(mu_)-1) > 1e-8 for mu_ in mus.values()): continue
    g = sum(2*np.real(np.outer(vs[m], vs[m].conj())*mus[m]) for m in EXPO)
    if all(isroot(g@y) for y in Rall):
        cnt += 1
        if any(np.allclose(x, q) for q in rho): orbit_hits += 1
print("   root-preserving isometries commuting with c (g theta = r):", cnt, "; of them with r in theta's orbit:", orbit_hits, " (expected: the 30 powers of c)")
RES["centralizer_count"] = cnt
# dispersion symmetry under all 16 sign choices
def Jeps(eps): return Cpow(0, eps)
print("   dispersion test: max over 40 random xi (|xi| ~ 0.5 and ~2) of |cos mu(J xi) - cos mu(xi)|, and of band phases of U2 (sorted) differences")
out = {}
for eps in itertools.product((1, -1), repeat=4):
    Je = Jeps(eps); assert np.allclose(Je@Je, -np.eye(8))
    dm = {}
    for scale in (0.5, 2.0):
        mx = 0; mb = 0
        for _ in range(40):
            x = rng.normal(size=8); x *= scale/np.linalg.norm(x)
            mx = max(mx, abs(np.mean(np.cos(rho@(Je@x)))-np.mean(np.cos(rho@x))))
            b1 = np.sort(np.angle(np.linalg.eigvals(U2(x)))); b2 = np.sort(np.angle(np.linalg.eigvals(U2(Je@x))))
            mb = max(mb, np.max(np.abs(np.exp(1j*b1)-np.exp(1j*b2))))
        dm[scale] = (mx, mb)
    out[eps] = dm
    print("   eps", eps, " |xi|=0.5: cos-mu %.2e bands %.2e | |xi|=2: cos-mu %.2e bands %.2e" % (dm[0.5][0], dm[0.5][1], dm[2.0][0], dm[2.0][1]))
RES["J_tests"] = {str(k): {str(s): list(v) for s, v in d.items()} for k, d in out.items()}
# harmonic-lattice condition (exact, integers): J_eps preserves all harmonics n (sum n_j m_j = 0 mod 30) except where sum eps_j n_j != 0 mod 4
Lam_gens = [(30, 0, 0, 0), (-7, 1, 0, 0), (-11, 0, 1, 0), (-13, 0, 0, 1)]
good = [e for e in itertools.product((1, -1), repeat=4) if all(sum(ej*nj for ej, nj in zip(e, g)) % 4 == 0 for g in Lam_gens[1:])]
print("   exact: sign choices with eps.n = 0 mod 4 on the generators (-7,1,0,0),(-11,0,1,0),(-13,0,0,1):", good, " (the generator (30,0,0,0) always gives 30 eps_1 = 2 mod 4: broken at harmonic order 30 only)")
# smallest harmonic orders broken by a wrong J, and the lowest order at which J_good breaks
def lowest(e):
    best = None
    for n in itertools.product(range(-30, 31), repeat=1):
        pass
    best = 99
    for n in itertools.product(range(-6, 7), repeat=4):
        if n == (0, 0, 0, 0): continue
        if sum(nj*m for nj, m in zip(n, EXPO)) % 30 == 0 and sum(e_*nj for e_, nj in zip(e, n)) % 4 != 0:
            best = min(best, sum(abs(x) for x in n))
    return best
print("   lowest harmonic order (|n|_1, n_j <= 6) breaking J_eps:", {e: lowest(e) for e in itertools.product((1, -1), repeat=4)})
# ---------- C(ii): preferred phase
print("\nC(ii) angle search; target 2/9 = %.9f (guide; fitted value 0.222222047)" % (2/9))
cands = {}
for m in (1, 7, 11, 13, 17, 19, 23, 29):
    cands["2 pi %d/30 rad" % m] = 2*math.pi*m/30
    cands["%d/30 turn" % m] = m/30
cands["pi/15"] = math.pi/15
cands["pocket-metric angle link0-link1 rad"] = math.acos(cos_step_G)
cands["Euclid angle link0-link1 rad"] = math.acos(rho[0]@rho[1]/2)
for m in EXPO: cands["kappa_%d" % m] = kap[m]['kappa_numeric']; cands["R_%d^2/2" % m] = Rj[m]**2/2; cands["PF_a^2 (plane %d)" % m] = pf[pfm[m]]**2
tot = []
for k_, v in cands.items():
    for tgt, nm in ((2/9, "2/9"),):
        tot.append((abs(v-tgt)/tgt, k_, v))
tot.sort()
for r_, k_, v in tot[:8]: print("   %-40s %.6f  rel diff from 2/9 = %.3f" % (k_, v, r_))
RES["angle_best"] = [(k_, v, r_) for r_, k_, v in tot[:8]]
json.dump(RES, open("<local-path>", "w"), indent=1, default=float)
