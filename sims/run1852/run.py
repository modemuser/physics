"""Run 1852: the coin's free angle against the mass. Writes only inside sims/run1852."""
import sys, json
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp
import lib1659 as LB
np.set_printoptions(linewidth=200, precision=5, suppress=True)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
rng = np.random.RandomState(1852)
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
Rev = LB.Rev
J8 = np.ones((8, 8)); J4 = np.ones((4, 4))
def Cchi(chi, n): return np.eye(n) + (np.exp(1j * chi) - 1) * np.ones((n, n)) / n
def phases(U): return np.sort(np.angle(np.linalg.eigvals(U)))
def setdist(p, q):
    p = np.exp(1j * np.asarray(p)); q = np.exp(1j * np.asarray(q)); used = set(); m = 0
    for x in p:
        d = [abs(x - y) if i not in used else 9 for i, y in enumerate(q)]; i = int(np.argmin(d)); used.add(i); m = max(m, d[i])
    return m
def E2(th, chi, a=1.0):
    D = np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]); return a * Rev @ D @ Cchi(chi, 8)
def E1(th, chi, a=1.0): return a * np.diag(np.exp(1j * th)) @ Cchi(chi, 4)
Gam = lambda q: np.prod(np.cos(np.asarray(q) / 2))

# ================= 1. exact charpoly (sympy)
say("== 1. plain walk, coin C_chi")
z, c = sp.symbols('z c'); a = sp.symbols('a1:5')
Dm = sp.diag(*a, *[1 / x for x in a]); Revs = sp.Matrix(sp.kronecker_product(sp.Matrix([[0, 1], [1, 0]]), sp.eye(4)))
Cs = sp.eye(8) + (c - 1) * sp.ones(8, 8) / 8
M = Revs * Dm * Cs
cp = sp.factor(sp.simplify((z * sp.eye(8) - M).det()))
Gs = sum(x + 1 / x for x in a) / 8
target = (z**2 - 1)**3 * (z**2 - (c - 1) * Gs * z - c)
ok = sp.simplify(cp - target) == 0
say("eight links: det(z - Rev D C_chi) = (z^2-1)^3 (z^2 - (c-1) G z - c), G = (1/8) sum (a_j + 1/a_j) = (1/4) sum cos theta_j, c = e^{i chi}: sympy exact:", ok)
RES['charpoly_E2_exact'] = bool(ok)
# bands: z = i e^{i chi/2} e^{+-i Om}, cos Om = sin(chi/2) G
Om = sp.symbols('Om', real=True); chis = sp.symbols('chi', real=True); Gg = sp.symbols('G', real=True)
zz = sp.I * sp.exp(sp.I * chis / 2) * sp.exp(sp.I * Om)
res = sp.simplify((zz**2 - (sp.exp(sp.I * chis) - 1) * Gg * zz - sp.exp(sp.I * chis)).subs(Gg, sp.cos(Om) / sp.sin(chis / 2)))
say("z = i e^{i chi/2} e^{+-i Om} with G sin(chi/2) = cos Om solves the quadratic: residual", sp.simplify(res.rewrite(sp.exp)))
# numeric check
mx = 0; mxf = 0
for _ in range(200):
    q = rng.uniform(-3, 3, 3); chi = rng.uniform(0, 2 * np.pi); th = sv @ q
    ph = phases(E2(th, chi)); G = Gam(q); Omg = np.arccos(np.clip(np.sin(chi / 2) * G, -1, 1))
    pred = np.sort(np.angle(np.r_[1j * np.exp(1j * chi / 2) * np.exp(1j * Omg), 1j * np.exp(1j * chi / 2) * np.exp(-1j * Omg), np.ones(3), -np.ones(3)]))
    mx = max(mx, setdist(ph, pred))
say("digits: 200 random (q, chi): max set distance eigenphases vs closed form (2 moving bands + six flat at +-1):", mx)
RES['E2_closed_form_maxerr'] = mx
say("=> with the coin -C_chi (= S_8 at chi = pi): z = e^{-i m} e^{+-i Om}, m = (pi - chi)/2, cos Om = cos m cos Phi, cos Phi = prod cos(q_a/2). centre phase -m per tick; at q = 0: Om = m, eigenvalues 1 and e^{-2 i m}.")
say("exact map: cos m = sin(chi/2), m = pi/2 - chi/2 (mod symmetries chi -> 2 pi - chi, m -> -m); Phi = lib03 phi_free = arccos prod cos(k_a/2), k = q: the combined step's Phi, same function")
# isotropy
q1, q2, q3, e = sp.symbols('q1 q2 q3 e', real=True)
sin2Phi = 1 - sp.cos(q1 / 2)**2 * sp.cos(q2 / 2)**2 * sp.cos(q3 / 2)**2
ser = sp.series(sin2Phi.subs({q1: e * q1, q2: e * q2, q3: e * q3}), e, 0, 6).removeO()
c2 = sp.simplify(ser.coeff(e, 2)); c4 = sp.simplify(ser.coeff(e, 4))
say("sin^2 Phi = e^2*", c2, " + e^4*", sp.factor(c4), "(exact series). 4th order anisotropy: x-axis", c4.subs({q1: 1, q2: 0, q3: 0}), " body diagonal (per |q|^4=9)", sp.nsimplify(c4.subs({q1: 1, q2: 1, q3: 1}) / 9))
say("so sin^2 Om = sin^2 m + cos^2 m sin^2 Phi: isotropic (|q|^2/4) at second order for every chi; at fourth order not (cubic term 4 sum_{a<b} q_a^2 q_b^2: body diagonal/axis ratio of the quartic coefficient =", float(c4.subs({q1: 1, q2: 1, q3: 1}) / 9 / c4.subs({q1: 1, q2: 0, q3: 0})), ")")
RES['iso'] = dict(c2=str(c2), c4=str(sp.factor(c4)))
# Grover point and E1
say("Grover point chi = pi: cos Om = G exactly: the massless scattering walk (cos omega = (1/4) sum cos theta_j), m = 0.")
# four links without reversal
say("\nfour forward links, no reversal: det(z - D C_chi) = prod(z - a_j) - (c-1)/4 sum_j a_j prod_{i!=j}(z - a_i); on z = e^{i s}: (1/4) sum_j cot((s - theta_j)/2) = cot(chi/2)")
mx = 0
for _ in range(100):
    q = rng.uniform(-3, 3, 3); chi = rng.uniform(0.3, 6); th = sv @ q
    for p in phases(E1(th, chi)):
        mx = max(mx, abs(np.mean(1 / np.tan((p - th) / 2)) - 1 / np.tan(chi / 2)) / (1 + abs(1 / np.tan(chi / 2))))
say("digits: cot equation holds on all four bands (100 random): max rel residual", mx)
say("E1 spectrum at q=0: {e^{i chi}, 1, 1, 1}; small q (chi = pi - 2m, coin -C_chi, m = 0.05), along x, lam = 0.01, 0.02:")
for lam in (0.01, 0.02):
    th = sv @ np.array([lam, 0, 0]); say("   ", phases(-E1(th, np.pi - 0.1)))
th = sv @ np.array([0.01, 0, 0]); p0 = phases(-E1(th, np.pi)); say("    massless (chi = pi) same q:", p0)
RES['E1_note'] = "four-link walk has no Lorentz shell; three bands move linearly (anisotropic), the N band stays near its rest phase"

# ================= 2. mass swap vs detuned coin
say("\n== 2. combined step (mass swap exp(-i m X)) against one coin angle on the 16 wires")
def blk16(k, chi, phi0=0.0, hand_chi=None):
    k = np.asarray(k, float); out = np.zeros((16, 16), complex)
    for off, G in ((0, LB.L), (8, LB.R)):
        Cn = -Cchi(chi, 8) * np.exp(1j * phi0)
        out[off:off + 8, off:off + 8] = Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ Cn
    return out
from lib03 import Uk, X16
# sanity: chi = pi gives U0
k = rng.uniform(-2, 2, 3); from lib03 import U0k
say("sanity chi = pi equals the massless step U0(k):", np.abs(blk16(k, np.pi) - U0k(k)).max())
from scipy.optimize import minimize
def best(k, m):
    tgt = phases(Uk(k, m)); bestv = (9, None)
    for chi0 in np.linspace(0, 2 * np.pi, 49):
        for phi0 in (0.0, -m, m):
            f = lambda x: setdist(phases(blk16(k, x[0], x[1])), tgt)
            r = minimize(f, [chi0, phi0], method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-12, maxiter=400))
            if r.fun < bestv[0]: bestv = (r.fun, r.x)
    return bestv
rows = []
for m in (0.05, 0.3):
    for kk in range(3):
        k = rng.uniform(-2.5, 2.5, 3)
        f, x = best(k, m)
        w0 = setdist(phases(blk16(k, np.pi - 2 * m)), phases(Uk(k, m)))
        w1 = setdist(phases(blk16(k, np.pi - 2 * m, -m)), phases(Uk(k, m)))
        rows.append(dict(m=m, k=k.tolist(), best_mismatch=float(f), chi_best=float(x[0]), phi0_best=float(x[1]), mism_chi_pi_minus_2m=float(w0), mism_with_centre_phase=float(w1)))
        say(f"m={m} k={np.round(k,2)}: best over (chi, phi0) set-distance {f:.3e} at chi={x[0]:.4f} phi0={x[1]:.4f}; at chi=pi-2m: {w0:.3e}; with centre phase -m: {w1:.3e}")
RES['swap_vs_coin'] = rows
# degeneracy / structure
k = rng.uniform(-2.5, 2.5, 3); m = 0.3
pa = phases(Uk(k, m)); pb = phases(blk16(k, np.pi - 2 * m))
say("eigenphases at one k, m = 0.3: mass swap:", pa); say("                          detuned coin pi-2m:", pb)
say("massless:", phases(U0k(k)))
# bands moved: count eigenvalues that change vs massless
def nmoved(p, p0): return int(sum(1 for x in p if min(abs(np.exp(1j * x) - np.exp(1j * y)) for y in p0) > 1e-6))
say("number of the 16 eigenvalues moved off the massless set: mass swap", nmoved(pa, phases(U0k(k))), "; detuned coin", nmoved(pb, phases(U0k(k))))
RES['moved'] = dict(swap=nmoved(pa, phases(U0k(k))), coin=nmoved(pb, phases(U0k(k))))
# the scattering walk's own Phi vs combined: the shell law holds for coin only on the two N-bands of E2

# ================= 3. tick's bit as hop, coin chi each tick
say("\n== 3. rings: the day operator with coin -C_chi every tick (E2: hop by e^{i g theta}, reversal) ")
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
B_ = BASIS_MAT12; Bt = B_.T.astype(float); Bti = np.linalg.inv(Bt)
def split(Mx): return np.rint(Bti @ Mx @ Bt).astype(np.int64)
C8o = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
def beta(j): return -LINKS_INT[j] - th12
Tm0 = split(refl12_root(beta(0)) @ C8o)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ROOTS]); RI = ROOT_INDEX
Widx = [RI[tuple(int(x) for x in (W_MAT @ np.array(r)))] for r in ROOTS]
Fv = np.array([int(np.array(r) @ C8 @ B_A) for r in ROOTS])
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)
def ring_gains(o): L = len(o); return [int(GAIN[o[t % L]]) for t in range(30)]
def AB(g): return sum(g[1::2]), sum(g[0::2])
def day(g, q, chi, mode="every"):
    th = sv @ np.asarray(q, float); D = np.eye(8, dtype=complex)
    for t in range(30):
        c_t = chi if (mode == "every" or g[t] != 0) else np.pi
        U = Rev @ np.diag(np.r_[np.exp(1j * g[t] * th), np.exp(-1j * g[t] * th)]) @ (-Cchi(c_t, 8))
        D = U @ D
    return D
wrap = lambda x: (x + np.pi) % (2 * np.pi) - np.pi
rows3 = []
m = 0.004; chi = np.pi - 2 * m
xdir = np.array([1.0, 0, 0]); bdir = np.ones(3) / np.sqrt(3)
say(f"m = {m} per tick (chi = pi - 2m); per ring: L f A B nbit | rest phases per day (sorted, nonzero) | exact -60 m = {-60*m:.5f} | massless speeds (x) | massive eigenphases at lam=0.002 along x")
for ri, o in enumerate(rings):
    g = ring_gains(o); A, Bc = AB(g); nb = sum(1 for x in g if x != 0)
    r0 = phases(day(g, 0 * xdir, chi)); rest = [round(float(x), 5) for x in r0 if abs(x) > 1e-9]
    r0b = phases(day(g, 0 * xdir, chi, "bit")); restb = [round(float(x), 5) for x in r0b if abs(x) > 1e-9]
    lam = 2e-3
    ph_m0 = phases(day(g, lam * xdir, np.pi)); ph_m = phases(day(g, lam * xdir, chi))
    v = np.max(np.abs(ph_m0)) / (15 * lam)
    rows3.append(dict(ring=ri, L=len(o), f=int(Fv[o[0]]), A=int(A), B=int(Bc), nbit=nb, rest_every=rest, rest_bit=restb, speed_x=float(v),
                      ph_m0=[float(x) for x in ph_m0], ph_m=[float(x) for x in ph_m]))
    if ri < 23: say(f"ring {ri:>2} L={len(o):>2} f={int(Fv[o[0]]):>3} A={A:>3} B={Bc:>3} nbit={nb:>2} | rest(every) {rest} | rest(bit-only) {restb} | speed_x {v:.4f}")
RES['rings'] = rows3
# law test on moving rings: eigenphases of D(q,m) vs sqrt(M^2 + w0^2) for each massless band w0: omega^2 = M^2 + w0^2 ?
say("\nshell test per ring (q along x, lam = 0.002 then 0.02): massive nonzero eigenphases vs sqrt(M^2 + w0^2) with M = 60 m (day) and w0 the massless band phases")
M_day = 60 * m
tests = []
for r in rows3:
    o = rings[r['ring']]; g = ring_gains(o)
    if r['speed_x'] < 1e-6: continue
    for lam in (0.002, 0.02):
        p0 = phases(day(g, lam * xdir, np.pi)); p1 = phases(day(g, lam * xdir, chi))
        w0 = np.abs(p0[np.abs(p0) > 1e-9]); w1 = np.abs(p1[np.abs(p1) > 1e-9])
        pred = np.sort(np.sqrt(M_day**2 + w0**2)); got = np.sort(w1)
        n = min(len(pred), len(got))
        tests.append(dict(ring=r['ring'], lam=lam, got=got.tolist(), w0=np.sort(w0).tolist()))
for r in rows3[:0]: pass
# summary: for ring where massless has top band w0 along x, print massive top band vs sqrt(M^2+w0^2) and vs w0 + (M^2/(2 w0))
for t in tests:
    if t['lam'] == 0.02 and t['ring'] in (0, 4, 8, 12, 22):
        w0 = np.array(t['w0']); got = np.array(t['got'])
        say(f"ring {t['ring']}: massless |w0| {np.round(w0,4)} | massive |w| {np.round(got,4)} | sqrt(M^2+w0^2) {np.round(np.sqrt(M_day**2 + w0**2),4)}")
RES['shell_tests'] = tests


# ---- effective generator per ring: exact day phases vs eig(H1(q;A,B) - M P_N), M = 60 m (every tick); bit-only: M = 2 m nbit
say("\n-- first-order effective generator H_eff = H1(q; A, B) - M P_N (H1 = -A Theta + B S Theta S, as run 1845), lam = 0.02, m = 0.004")
S8n = np.ones((8, 8)) / 4 - np.eye(8); Pw8 = np.ones((8, 8)) / 8
def H1E2(A, B, th):
    Th = np.diag(np.r_[th, -th]).astype(complex); return -A * Th + B * S8n @ Th @ S8n
heff = []
for r in rows3:
    g = ring_gains(rings[r['ring']]); A, Bc = r['A'], r['B']
    for dn, d in (("x", xdir), ("b", bdir)):
        th = sv @ (0.02 * d)
        ex = np.sort(phases(day(g, 0.02 * d, chi)))
        Hh = H1E2(A, Bc, th) - 60 * m * Pw8; ev = np.sort(np.linalg.eigvalsh((Hh + Hh.conj().T) / 2))
        exb = np.sort(phases(day(g, 0.02 * d, chi, "bit")))
        Hb = H1E2(A, Bc, th) - 2 * m * r['nbit'] * Pw8; evb = np.sort(np.linalg.eigvalsh((Hb + Hb.conj().T) / 2))
        heff.append(dict(ring=r['ring'], dir=dn, err_every=float(np.abs(ev - ex).max()), err_bit=float(np.abs(evb - exb).max())))
say("max |eig(H_eff) - exact day phases| over 23 rings, x and body diagonal: every-tick coin", max(h['err_every'] for h in heff), "; bit-only coin (M = 2 m nbit)", max(h['err_bit'] for h in heff))
RES['H_eff_check'] = heff
say("shell for A = B rings (iso cone, speed |A|/15 of light): (omega + M/2)^2 = (M/2)^2 + w0^2, w0 = |A| |q| (digits check above), i.e. mass 30 m = 15 (pi - chi) per day. For A = -B (ring 22 and the A != B rings) the N mode sits on top of a cone: rest frequency M, no mixing with the iso cone.")
for ri in (0, 4, 8):
    r = rows3[ri]; g = ring_gains(rings[ri]); A = r['A']
    for lam in (0.02, 0.1):
        ex = np.sort(phases(day(g, lam * xdir, chi))); w0 = abs(A) * lam * 0.5 * 2 / 2 if False else None
        ph0 = np.abs(phases(day(g, lam * xdir, np.pi))).max(); Mh = 30 * m
        pr = np.sort([-Mh + np.sqrt(Mh**2 + ph0**2), -Mh - np.sqrt(Mh**2 + ph0**2)])
        say(f"ring {ri} lam {lam}: exact extreme phases {ex[0]:.5f}, {ex[-1]:.5f}; (omega+M/2)^2 form {pr[0]:.5f}, {pr[1]:.5f}")

# ================= 4. gauge: P_N does not commute with the hop
say("\n== 4. is chi a frame-number phase? commutator of the N projector with the hop")
Pw = np.ones((8, 8)) / 8
for lam in (0, 0.01, 0.1, 1.0):
    th = sv @ (lam * bdir); Dm = np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]); Mm = Rev @ Dm
    say(f"|q|={lam}: ||[P_N, Rev D(q)]|| = {np.linalg.norm(Pw @ Mm - Mm @ Pw):.5f}")
# U_chi vs U_pi * exp(i (chi-pi) Q) for any Q diagonal in link basis? best diagonal gauge: spectrum compare with shifted spectrum
q = np.array([0.7, -0.4, 0.9]); th = sv @ q; chi_t = np.pi - 0.6
pa = phases(-E2(th, chi_t, 1.0) * -1)  # E2 with C_chi
pg = phases(-E2(th, np.pi, 1.0) * -1)
say("spectrum of (Rev D)(-C_chi) at a generic q, chi = pi - 0.6:", phases(Rev @ np.diag(np.r_[np.exp(1j*th), np.exp(-1j*th)]) @ (-Cchi(chi_t, 8))))
say("spectrum of the Grover walk at that q:                    ", phases(Rev @ np.diag(np.r_[np.exp(1j*th), np.exp(-1j*th)]) @ (-Cchi(np.pi, 8))))
say("a constant-charge phase e^{i s Q} would move every Q-eigenvalue rigidly; the six flat bands (+-1) are fixed and the two moving ones move by non-rigid amounts: no gauge transformation (only the N mode at rest).")
# exact statement: U_chi = U_pi exp(i (chi-pi) P_N)  (as operators, tick by tick); a gauge transformation needs [U, P_N] = 0
Up = Rev @ np.diag(np.r_[np.exp(1j*th), np.exp(-1j*th)]) @ (-Cchi(np.pi, 8)); Uc = Rev @ np.diag(np.r_[np.exp(1j*th), np.exp(-1j*th)]) @ (-Cchi(chi_t, 8))
say("operator identity U_chi = U_pi exp(i (chi - pi) P_N) (coin -C_chi = -C_pi e^{i(chi-pi)... }): |diff| =", np.abs(Uc - Up @ (np.eye(8) + (np.exp(1j * (chi_t - np.pi)) - 1) * Pw)).max(), "(exact)")
say("[U_pi, P_N] norm at that q:", np.linalg.norm(Up @ Pw - Pw @ Up))
RES['commutator'] = float(np.linalg.norm(Up @ Pw - Pw @ Up))

# ================= 5. natural values; ring index vs coin angle
say("\n== 5. natural values of chi: m = (pi - chi)/2 per tick; per-day rest phase of the N mode: 30 (chi - pi) = -60 m")
for nm, ch in (("pi", np.pi), ("pi - 2pi/30", np.pi - 2 * np.pi / 30), ("pi + 2pi/30", np.pi + 2 * np.pi / 30), ("pi/2", np.pi / 2), ("0", 0.0)):
    mm = (np.pi - ch) / 2
    say(f"chi = {nm}: m = {mm:.5f}; per-day N-mode phase 60 m = {60*mm:.5f} = {60*mm/(2*np.pi):.4f} x 2pi; speed of shell at rest: Om(0) = |m|; light-like q: sin^2 Om = sin^2 m + cos^2 m |q|^2/4")
# ring index mu: U_ring(0) = shift (x) C: tick eigenphases 2 pi mu/L + {0, pi x3}; equivalent chi?
say("\nring index vs coin: single label, detuned coin: N-mode at rest per tick e^{i(chi+pi)} (coin -C_chi); ring Fourier mode mu with Grover coin: e^{2 pi i mu/L} on the (N) state. Per day: 30(chi-pi) vs 30*2pi mu/L.")
for L_ in (2, 3, 5, 30):
    for mu in range(1, L_):
        chi_mu = np.pi + 2 * np.pi * mu / L_  # same per-tick phase on N as ring mode mu
        pass
# explicit numeric test at q != 0: ring Fourier-mode block vs single-label walk with chi_mu, ring with all gains 1 (all hops same): then U = shift (x) S8-like
def ring_U(g, th, L_, chi=np.pi):
    # states (a, wire): psi'(a+1) = S_a (-C) psi(a), E2 version; build 8L x 8L
    N = 8 * L_; U = np.zeros((N, N), complex)
    for a in range(L_):
        S_a = Rev @ np.diag(np.r_[np.exp(1j * g[a] * th), np.exp(-1j * g[a] * th)]) @ (-Cchi(chi, 8))
        b = (a + 1) % L_; U[8 * b:8 * b + 8, 8 * a:8 * a + 8] = S_a
    return U
res5 = []
for L_ in (2, 3, 5):
    g = [1] * L_; th = sv @ np.array([0.5, 0.3, -0.2]); U = ring_U(g, th, L_)
    p = phases(U)
    # single-label walk with gains 1 and detuned coin chi_mu: eigenphases of E2 with chi = pi + 2 pi mu/L ... compare set to ring spectrum restricted to mode mu
    for mu in range(L_):
        # Fourier mode mu: eigenvalues of sum_a over blocks: (1/...) shift => S e^{-2 pi i mu/L}-type: U^L-related; compute directly
        Uf = np.zeros((8, 8), complex)
        for a in range(L_): pass
        # with all gains equal, U = shift (x) S: mode mu has block e^{-2 pi i mu/L} S
        Smode = np.exp(-2j * np.pi * mu / L_) * (Rev @ np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]) @ (-Cchi(np.pi, 8)))
        # as ring_U builds psi'(a+1) = S psi(a): eigen e^{+-...}; compare full set
        res5.append((L_, mu))
    ring_all = set(np.round(p, 6)); union = []
    for mu in range(L_):
        for s in phases(Rev @ np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]) @ (-Cchi(np.pi, 8))): union.append(round(float(wrap(s + 2 * np.pi * mu / L_)), 6))
    d = setdist(sorted(union), sorted(p))
    # detuned single-label: does phase shift of the whole block equal coin detuning? eigenphases of single label with chi_mu
    mu = 1; chim = np.pi + 2 * np.pi * mu / L_
    ps = phases(Rev @ np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]) @ (-Cchi(chim, 8)))
    ph_shift = sorted(wrap(phases(Rev @ np.diag(np.r_[np.exp(1j * th), np.exp(-1j * th)]) @ (-Cchi(np.pi, 8))) + 2 * np.pi * mu / L_))
    dd = setdist(ps, ph_shift)
    say(f"ring all-gains-1 L={L_}: spectrum of the ring walk = union over mu of (Grover block phases + 2 pi mu/L): set-dist {d:.1e}; mode mu = 1 against single-label walk with chi = pi + 2pi mu/L: set-dist {dd:.3f} (rigid shift of all 8 vs the N band only)")
    res5.append(dict(L=L_, union_dist=float(d), detuned_vs_shift=float(dd)))
RES['ring_vs_coin'] = [x for x in res5 if isinstance(x, dict)]
# day stroboscope equivalence: day phase on N mode
say("day phase on N mode at q = 0: coin: 30 (chi - pi) ; ring mode mu: 30 * 2 pi mu / L (rigid on all 8 wires) = 2 pi mu (30/L) = 0 mod 2pi: the day hides mu; the coin angle chi = pi + 2 pi mu/(30) hides to 0 mod 2pi on the N mode only: chi_mu = pi - 2 pi j/30 (j integer) is invisible to the day on the N mode and absent for the other seven wires.")
json.dump(RES, open('<local-path>', 'w'), indent=1, default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o))
open('<local-path>', 'w').write("\n".join(OUT))
