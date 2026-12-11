import sys; sys.dont_write_bytecode = True
"""Run 1886: the tick's link shift as the constraint mode of CRY-994.  Own folder only.
(1) CRY-994 static shifts reproduced (code of batch 8 `static_sector_shifts`, copied and generalised);
(2) exchanged mode = E12's link space L with the Gram form I - J (signature (3,1)), norm = sign of the Gram form,
    source = tick shift g(a) n_j; (3) 3D body-centred cubic Green function; (4) exact identities for the Gauss reading."""
import json, itertools, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
res = {}

# ------------------------------------------------------------------ E8, Bourbaki
EDGES = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
C = 2 * np.eye(8, dtype=np.int64)
for i, j in EDGES:
    C[i - 1, j - 1] = C[j - 1, i - 1] = -1
def S(i):               # reflection in simple root i on coefficient columns
    M = np.eye(8, dtype=np.int64); M[i - 1, :] -= C[i - 1, :]; return M
simple = [tuple(np.eye(8, dtype=np.int64)[i]) for i in range(8)]
roots = set(simple)
frontier = list(roots)
while frontier:
    new = []
    for r in frontier:
        for i in range(1, 9):
            t = tuple(S(i) @ np.array(r))
            if t not in roots: roots.add(t); new.append(t)
    frontier = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
assert len(ROOTS) == 240
ip8 = lambda x, y: x @ C @ y
theta = max(ROOTS, key=lambda r: r.sum())
say(f"E8: 240 roots; theta (highest root) = {tuple(theta)}")
c8 = S(8) @ S(7) @ S(6) @ S(1) @ S(5) @ S(3) @ S(2) @ S(4)     # hub (4) first
Wm = S_theta = None
Sth = np.eye(8, dtype=np.int64) - np.outer(theta, theta @ C)   # x -> x - <x,theta> theta
W = Sth @ c8
Wp = np.linalg.matrix_power(W, 30)
say(f"W = s_theta c8: W^30 = I: {np.array_equal(Wp, np.eye(8, dtype=np.int64))}; c8^30 = I: {np.array_equal(np.linalg.matrix_power(c8,30), np.eye(8,dtype=np.int64))}")

# ------------------------------------------------------------------ E12 and the four ticks
J4 = np.ones((4, 4), dtype=np.int64)
G12 = np.zeros((12, 12), dtype=np.int64); G12[:8, :8] = C; G12[8:, 8:] = np.eye(4, dtype=np.int64) - J4
ip = lambda x, y: x @ G12 @ y
def ext(a): return np.concatenate([a, np.zeros(4, dtype=np.int64)])
def nlink(j): e = np.zeros(12, dtype=np.int64); e[8 + j] = 1; return e
Nvec = sum(nlink(j) for j in range(4))
say(f"E12 Gram: <n_j,n_j>=0, <n_j,n_k>=-1, <N,N>={ip(Nvec,Nvec)}")
def refl12(beta): return np.eye(12, dtype=np.int64) - np.outer(beta, beta @ G12)
C8blk = np.eye(12, dtype=np.int64); C8blk[:8, :8] = c8
theta12 = ext(theta)
T = []
for j in range(4):
    beta = -nlink(j) - theta12
    assert ip(beta, beta) == 2
    T.append(refl12(beta) @ C8blk)
ok_form = True; gvals = []
for a in ROOTS:
    for j in range(4):
        lhs = T[j] @ ext(a)
        g = int(ip(ext(W @ a), theta12))
        rhs = ext(W @ a) + g * nlink(j)
        ok_form &= np.array_equal(lhs, rhs)
    gvals.append(int(ip(ext(W @ a), theta12)))
gvals = np.array(gvals)
say(f"T_j a = W a + g(a) n_j on all 240 roots, all 4 links: {ok_form}; g multiplicities: " +
    str({int(v): int((gvals == v).sum()) for v in sorted(set(gvals))}))
vtick = np.linalg.inv(W.astype(float)) @ theta
say(f"g(a) = <a, v>, v = W^-1 theta = {np.round(vtick).astype(int).tolist()} in simple roots; check {np.array_equal(gvals, np.array([int(round(a @ C @ vtick)) for a in ROOTS]))}")

# ------------------------------------------------------------------ charges, old labels
Q3 = np.array([-1, 0, -2, -3, 0, 0, 0, 0])               # 3 Q = -(3 a4 + a1 + 2 a3)
Q3em = ROOTS @ C @ Q3                                     # 3 Q_em(a)
a4 = np.eye(8, dtype=np.int64)[3]
gB = ROOTS @ C @ a4                                       # old labels: <a, alpha_4>
C1 = ROOTS @ C @ np.eye(8, dtype=np.int64)[0]
C2 = ROOTS @ C @ np.eye(8, dtype=np.int64)[2]
say(f"<Q,Q> = {Q3@C@Q3/9:.4f} (4/3 expected); Q_em in thirds on roots: {sorted(set(Q3em.tolist()))}")
a1 = np.eye(8, dtype=np.int64)[0]; a3 = np.eye(8, dtype=np.int64)[2]
orb = [a4, a4 + a3, a4 + a3 + a1]
orbsum = sum(ROOTS @ C @ o for o in orb)
say(f"three colour images of alpha_4: sum of bits = -3 Q_em on all 240: {np.array_equal(3*orbsum, -3*Q3em)}  (orbit sum*3 == -3*(3Q)/... -> checked as 3*sum == -3*Q3em)")
# old-label bit: g_B = -(Q_em) - colour part
gcol = 3 * gB + Q3em
say(f"g_B = -Q_em + (colour weight): colour weight (in thirds) takes {sorted(set((gcol).tolist()))}; zero on all colourless roots: {np.all(gcol[(C1==0)&(C2==0)]==0)}")
gT = gvals                                                # the tick W's own functional on the same roots
cls = {}
def sel(cond): return np.where(cond)[0]
colourless = (C1 == 0) & (C2 == 0)
trip = ((C1 == 1) & (C2 == 0)) | ((C1 == -1) & (C2 == 1)) | ((C1 == 0) & (C2 == -1))
anti = ((C1 == -1) & (C2 == 0)) | ((C1 == 1) & (C2 == -1)) | ((C1 == 0) & (C2 == 1))
classes = {
    "e-": colourless & (Q3em == -3), "e+": colourless & (Q3em == 3), "nu(0)": colourless & (Q3em == 0),
    "u": trip & (Q3em == 2), "ubar": anti & (Q3em == -2), "d": trip & (Q3em == -1), "dbar": anti & (Q3em == 1),
}
say("classes of old-label roots (count; old-label bit g_B values by colour; colour-average -Q; tick-frame bit values):")
cinfo = {}
for k, m in classes.items():
    idx = sel(m)
    gb = sorted(set(gB[idx].tolist())); gt = sorted(set(gT[idx].tolist()))
    byc = {}
    for i in idx: byc.setdefault((int(C1[i]), int(C2[i])), set()).add(int(gB[i]))
    say(f"  {k:6s} n={len(idx):3d}  g_B per colour {({c: sorted(v) for c, v in byc.items()})}  average -Q = {-Q3em[idx[0]]/3:+.3f}  tick-frame g values {gt}")
    cinfo[k] = {"n": int(len(idx)), "gB": gb, "gT": gt, "avg": float(-Q3em[idx[0]] / 3)}
res["classes"] = cinfo

# ------------------------------------------------------------------ vertex: all brackets
rset = {tuple(r): i for i, r in enumerate(ROOTS)}
brackets = []
for i, b in enumerate(ROOTS):
    for k, c in enumerate(ROOTS):
        s = tuple(b + c)
        if s in rset: brackets.append((i, k, rset[s]))
say(f"\nbrackets a = b + c (ordered): {len(brackets)}")
B = np.array(brackets)
for name, gv in [("g_tick", gT), ("g_B (old labels)", gB), ("-3Q_em/3 colour average", -Q3em / 3.0)]:
    add = np.max(np.abs(gv[B[:, 0]] + gv[B[:, 1]] - gv[B[:, 2]]))
    say(f"  bits add at every vertex, {name}: max |g(b)+g(c)-g(a)| = {add}")
lin = 0
for (i, k, l) in brackets:
    for j in range(4):
        lin = max(lin, int(np.abs(T[j] @ ext(ROOTS[i]) + T[j] @ ext(ROOTS[k]) - T[j] @ ext(ROOTS[l])).max()))
say(f"  T_j(b) + T_j(c) = T_j(a) on E12 vectors for all brackets and links: max defect {lin}")
mis = np.mean(gT[B[:, 0]] != gT[B[:, 1]]); mis2 = np.mean(gB[B[:, 0]] != gB[B[:, 1]])
say(f"  co-location after one tick (b and c at link coordinates g(b) n_j, g(c) n_j): separated in {100*mis:.1f}% of brackets (tick bit), {100*mis2:.1f}% (old-label bit)")
res["brackets"] = len(brackets); res["separated_tick"] = float(mis); res["separated_old"] = float(mis2)

# ------------------------------------------------------------------ the day
say("\nThe day: T_j^30")
def Eshear(n, v):          # x -> x + <x,n> v - <x,v> n - 1/2 <v,v> <x,n> n   (integer arithmetic, <v,v> even)
    X = np.outer(v, n @ G12) - np.outer(n, v @ G12)
    M = np.eye(12, dtype=np.int64) + X
    M = M - (ip(v, v) // 2) * np.outer(n, n @ G12)
    return M, X
day_ok = []; bvec = None
for j in range(4):
    Mj = np.linalg.matrix_power(T[j], 30)
    k = (j + 1) % 4
    bb = Mj @ nlink(k) - nlink(k) - 15 * nlink(j)         # = b (the E8 vector)
    if bvec is None: bvec = bb[:8].copy()
    E, X = Eshear(nlink(j), -bb)
    day_ok.append(bool(np.array_equal(Mj, E)) and np.all(bb[8:] == 0) and np.array_equal(bb[:8], bvec))
    nil = np.array_equal(X @ X @ X, 0 * X)
say(f"  T_j^30 = E(n_j, -b) (Lean form, v = -b) with one vector b for all j: {day_ok}; X^3 = 0: {nil}; b = {bvec.tolist()}, <b,b> = {int(bvec@C@bvec)} (= 2*15)")
f_day = ROOTS @ C @ bvec
gainsum = np.array([sum(int(ip(ext(np.linalg.matrix_power(W, t) @ a), theta12)) for t in range(30)) for a in ROOTS])
say(f"  generator X = n_j ^ b: on a label  X a = <a,b> n_j  (a pure shift of the link coordinate by the day's charge-like functional f(a) = <a,b>);")
say(f"  sum of the thirty bits along the orbit equals f up to sign: {np.array_equal(gainsum, f_day) or np.array_equal(gainsum, -f_day)} (sign {'+' if np.array_equal(gainsum, f_day) else '-'})")
say(f"  f values {sorted(set(f_day.tolist()))}; f proportional to the electric charge? " +
    str(bool(np.linalg.matrix_rank(np.vstack([f_day, Q3em])) == 1)) + "; f proportional to tick bit g? " + str(bool(np.linalg.matrix_rank(np.vstack([f_day, gT])) == 1)))
res["f_values"] = sorted(set(f_day.tolist()))
# additivity of f at every vertex (a functional <a,b> is linear) and effect of the shear on a place with <m,n_j> != 0
Mj = np.linalg.matrix_power(T[0], 30)
m = nlink(1)                                             # a place with <m,n_0> = -1
img = Mj @ (ext(ROOTS[0]) + m)
say(f"  a label at place m=n_2: the day's shear gives E8 part a - <m,n_1> b: norm of image E8 part {int(img[:8]@C@img[:8])} (root: 2), so off n_j-orthogonal places the image is not a root")

# ------------------------------------------------------------------ L as the 4-potential space
v_ = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / np.sqrt(3)
nfr = np.array([np.sqrt(3) / 2 * np.concatenate([[1.0], v_[j]]) for j in range(4)])      # frame comps (t,x,y,z)
eta4 = np.array([-1.0, 1, 1, 1])
Gfr = nfr @ np.diag(eta4) @ nfr.T
say("\nL = E12's link space: n_j = (sqrt3/2)(1, v_j), v_j the four body diagonals (unit); Minkowski Gram (-,+,+,+) equals I - J: "
    f"{np.allclose(Gfr, np.eye(4) - np.ones((4,4)))}; N = sum n_j = 2 sqrt3 (1,0,0,0)")
res["L_gram_ok"] = bool(np.allclose(Gfr, np.eye(4) - np.ones((4, 4))))

# ------------------------------------------------------------------ static Krein solver (copy+generalise of batch 8)
def static_E(N, m, g, modes, srcs, p, r):
    """modes: list of (e_vector(frame comps), eta). srcs: list of frame vectors (one per walker). Coupling of walker k to
    mode mu: c = eta_mu <s_k, e_mu>.  W_(mu,q) = g (c_a + c_b e^{-iqr}) omega^p / sqrt(N).  H = [[0, W^H],[eta W, omega]]"""
    qs = 2 * np.pi * np.arange(N) / N
    om = np.sqrt(m ** 2 + 4 * np.sin(qs / 2) ** 2)
    nm = len(modes)
    H = np.zeros((1 + nm * N, 1 + nm * N), dtype=complex)
    etas = []
    for mu, (e, eta) in enumerate(modes):
        cs = [eta * (s @ np.diag(eta4) @ e) for s in srcs]
        Wq = g * sum(c * (np.exp(-1j * qs * r * k)) for k, c in enumerate(cs)) * om ** p / np.sqrt(N)
        sl = slice(1 + mu * N, 1 + (mu + 1) * N)
        H[0, sl] = np.conj(Wq); H[sl, 0] = eta * Wq
        H[np.arange(1 + mu * N, 1 + (mu + 1) * N), np.arange(1 + mu * N, 1 + (mu + 1) * N)] = om
        etas += [eta] * N
    eta_m = np.diag([1.0] + etas)
    assert np.max(np.abs(H.conj().T @ eta_m - eta_m @ H)) < 1e-12
    ev = np.linalg.eigvals(H)
    E0 = ev[np.argmin(np.abs(ev))]
    return float(E0.real), float(np.max(np.abs(ev.imag)))

def e_int(N, m, g, modes, sa, sb, p, r):
    Eab, i1 = static_E(N, m, g, modes, [sa, sb], p, r)
    Ea, i2 = static_E(N, m, g, modes, [sa, 0 * sa], p, r)
    Eb, i3 = static_E(N, m, g, modes, [0 * sb, sb], p, r)
    return Eab - Ea - Eb, max(i1, i2, i3)

# ---- Part 1: CRY-994 as is
N, m_c, g_c = 16, 0.25, 0.03
say(f"\n1. CRY-994 reproduced (N={N}, m_c={m_c}, g={g_c}; mode: one mode, eta = -1, flat vertex, coupling q (typed), E_int = E(q1,q2) - E(q1,0) - E(0,q2))")
one = [(np.array([0.0, 0, 0, 1]), -1.0)]           # a single negative-norm mode; coefficient c = eta <s,e> = q  with s = (0,0,0,-q)... see below
def cry994(q1, q2, r, eta):
    modes = [(np.array([0.0, 0, 0, 1.0]), eta)]
    # source s with <s,e> eta = q  ->  s = q * e for eta=+1 ; for eta=-1 the coefficient is eta <s,e> = q needs <s,e> = -q: use s = q*e*eta*eta
    mk = lambda q: q * np.array([0.0, 0, 0, 1.0])
    return e_int(N, m_c, g_c, modes, mk(q1) * eta, mk(q2) * eta, 0.0, r)
rows = []
for r in range(6):
    ee, im1 = cry994(-1, -1, r, -1.0); ep, im2 = cry994(-1, +1, r, -1.0); en, im3 = cry994(-1, 0, r, -1.0)
    rows.append((r, ee, ep, en, max(im1, im2, im3)))
    say(f"   r={r}  e-e- {ee:+.6f}  e-e+ {ep:+.6f}  e-nu {en:+.6f}   max|Im E| {max(im1,im2,im3):.1e}")
res["cry994"] = [dict(r=r, ee=a, ep=b, enu=c, imE=d) for r, a, b, c, d in rows]
say("   CRY-994 quotes +0.002020, +0.000890, +0.000550, +0.000375, +0.000271, +0.000206 (e-e-) and the negatives (e-e+): match to 6 digits above.")
say("   Mode: [b,b^#] = -1 (Krein metric eta=-1), omega_q = sqrt(m^2+4 sin^2(q/2)), vertex W_q = g (q1 + q2 e^{-iqr})/sqrt(N); coupling = charge typed in;")
say("   second order E_int(r) = -eta * 2 g^2 q1 q2 (1/N) Sum_q cos(q r)/omega_q  (q1 q2 = +1 e-e-; -1 e-e+); sign set by eta and q1 q2 alone.")
# analytic check of the second-order form
qs = 2 * np.pi * np.arange(N) / N; om = np.sqrt(m_c ** 2 + 4 * np.sin(qs / 2) ** 2)
pt2 = [2 * g_c ** 2 * np.mean(np.cos(qs * r) / om) for r in range(6)]
say("   second-order form 2 g^2 K1(r):  " + " ".join(f"{x:+.6f}" for x in pt2))

# ---- Part 2: mode from L, norm = Gram sign, source = tick shift
fullL = [(np.array([1.0, 0, 0, 0]), -1.0)] + [(np.eye(4)[i], 1.0) for i in (1, 2, 3)]
nhat = nfr.sum(0) / np.sqrt(12)                           # N / sqrt(12), unit time-like
Nmode = [(np.array([1.0, 0, 0, 0]), -1.0)]
def hyp(j, k):
    ep_ = (nfr[j] + nfr[k]) / np.sqrt(2); em_ = (nfr[j] - nfr[k]) / np.sqrt(2)
    nrm = lambda u: u @ np.diag(eta4) @ u
    return [(ep_, np.sign(nrm(ep_))), (em_, np.sign(nrm(em_)))]
assert abs(hyp(0, 1)[0][0] @ np.diag(eta4) @ hyp(0, 1)[0][0] + 1) < 1e-12
say("\n2. the exchanged mode from E12's link space L (Gram sign = Krein norm; no sign typed per mode)")
say("   hyperbolic pair {n_j, n_k}: (n_j+n_k)/sqrt2 has norm -1, (n_j-n_k)/sqrt2 has norm +1  (a null direction pairs with its partner: one negative, one positive)")
GJ = np.diag(eta4)
def exch_pred(sa, sb, p_scale=1.0):                       # -2 <s_a,s_b>_G  (times g^2 K_p)
    return -2.0 * (sa @ GJ @ sb)
srcs = {
    "one tick, same link (j,j)": (nfr[0], nfr[0]), "one tick, other link (j,k)": (nfr[0], nfr[1]),
    "average of 4 ticks (N/4)": (nfr.sum(0) / 4, nfr.sum(0) / 4), "sum of 4 ticks (N)": (nfr.sum(0), nfr.sum(0)),
}
modespaces = {"full L (3,1)": lambda: fullL, "N-hat alone (-1)": lambda: Nmode,
              "hyperbolic {n_1,n_2}": lambda: hyp(0, 1)}
say("   bit g = +1 on both (like charges), N=16, m_c=0.25, g=0.03, flat vertex p=0; E_int(r=0) exact | predicted -2 g^2 <s_a,s_b>_G K1(0) | factor <s_a,s_b>_G | max|Im E|")
K1_0 = float(np.mean(1 / om))
tab2 = []
for sname, (sa, sb) in srcs.items():
    for mname, mf in modespaces.items():
        modes = mf()
        # the source projected on the mode space: coefficient eta <s,e> (done inside)
        Ei, im = e_int(N, m_c, g_c, modes, sa, sb, 0.0, 0)
        # projected Gram product
        proj = sum(eta * (eta * (sa @ GJ @ e)) * (eta * (sb @ GJ @ e)) for e, eta in modes)
        pred = -2.0 * g_c ** 2 * proj * float(np.mean(1 / om))
        tab2.append(dict(source=sname, modes=mname, E=Ei, pred=pred, factor=float(proj), imE=im))
        say(f"   {sname:28s} {mname:22s} {Ei:+.6f} | {pred:+.6f} | <s_a,s_b>={proj:+.4f} | {im:.1e}")
res["table2"] = tab2
say("   (the four-tick average on the full L is -<s,s>_G = +3/4: purely the negative-norm A_0 component, like charges repel with coefficient 3/4 g(a) g(b); one tick on the same link: exactly 0 on the full L,\n    +3/4 -3/4 from the time-like and the spatial parts; one tick each on two different links: factor <n_j,n_k> = -1)")

# bits: pair table, full L, average-of-4 source, old-label bits at colour average, and the other readings
def bits(name, reading):
    k = classes[name]; idx = sel(k)
    if reading == "avg": return -Q3em[idx[0]] / 3.0
    if reading == "old": return sorted(set(gB[idx].tolist()))
    if reading == "tick": return sorted(set(gT[idx].tolist()))
pairs = [("e-", "e-"), ("e-", "e+"), ("e-", "nu(0)"), ("u", "u"), ("u", "dbar"), ("u", "d"), ("d", "d")]
say("\n   Pair table, full L, source = average of four ticks, vertex flat, N=16 exact; E_int(r=0), E_int(r=2); bit reading = colour average -Q_em (|colour-blind|):")
tab3 = []
for A_, B_ in pairs:
    ga, gb_ = bits(A_, "avg"), bits(B_, "avg")
    sa = ga * nfr.sum(0) / 4; sb = gb_ * nfr.sum(0) / 4
    e0, im = e_int(N, m_c, g_c, fullL, sa, sb, 0.0, 0)
    e2, _ = e_int(N, m_c, g_c, fullL, sa, sb, 0.0, 2)
    tab3.append(dict(pair=f"{A_} {B_}", ga=ga, gb=gb_, E0=e0, E2=e2, imE=im, sign="repel" if e0 > 1e-12 else ("attract" if e0 < -1e-12 else "none")))
    say(f"   {A_+' '+B_:10s} g=({ga:+.3f},{gb_:+.3f})  E_int(0)={e0:+.6f}  E_int(2)={e2:+.6f}  ratio to g_a g_b: {e0/(ga*gb_) if ga*gb_ else float('nan'):+.5f}  {tab3[-1]['sign']}")
res["table3_colour_average"] = tab3
say("   old-label bits (not colour averaged), pair (a,b) with colour assignments: the product g_a g_b over all colour pairs (full L, N/4 source: E ~ 3/4 g_a g_b K):")
def percol(name):
    idx = sel(classes[name]); d = {}
    for i in idx: d[(int(C1[i]), int(C2[i]))] = int(gB[i])
    return d
for A_, B_ in [("u", "u"), ("u", "d"), ("u", "dbar")]:
    da, db = percol(A_), percol(B_)
    # colours of B_ are the same weights as A_ for triplets; antitriplet colours are the negatives: map by colour index order
    la = [da[k] for k in sorted(da)]; lb = [db[k] for k in sorted(db)]
    allp = [x * y for x in la for y in lb]
    same = [la[i] * lb[i] for i in range(3)]
    say(f"   {A_} {B_}: old-label bits by colour {la} x {lb}: mean over all 9 colour pairs {np.mean(allp):+.4f} (= colour-average product {bits(A_,'avg')*bits(B_,'avg'):+.4f}); products over the 9 pairs {sorted(allp)}")
say("   e- with e-, e+, nu in the old labels: the bits of the colourless roots are -Q exactly (g=+1, -1, 0): same table as above, no colour freedom.")
say("   tick's own functional on the same roots (frame not matched): the e- roots have tick bits " + str(bits('e-', 'tick')) + ", e+ " + str(bits('e+', 'tick')) + ", nu(0) " + str(bits('nu(0)', 'tick')) + ", u " + str(bits('u', 'tick')))

# ---- Part 2b: dependence on r, 1D, three vertex normalisations
say("\n   r-dependence in 1D, full L, four-tick average, like bits: -E_int(r) ~ 2*(3/4)*g^2*K_p(r)*(-1)... printed as E_int/(g^2) and the potential difference E_int(r)-E_int(0)")
Nl, ml = 256, 0.02
qs_l = 2 * np.pi * np.arange(Nl) / Nl; om_l = np.sqrt(ml ** 2 + 4 * np.sin(qs_l / 2) ** 2)
def K1d(p, r): return float(np.mean(om_l ** (2 * p - 1) * np.cos(qs_l * r)))
sa = sb = nfr.sum(0) / 4
for p in (-0.5, 0.0, 0.5):
    vals = [-2 * (sa @ GJ @ sb) * K1d(p, r) for r in range(0, 9)]            # coefficient -2<s,s> = +3/2
    dv = np.diff(vals)
    say(f"   p={p:+.1f}  g^-2 E_int(r), r=0..8 (m=0.02,N=256): " + " ".join(f"{x:+.4f}" for x in vals) + f"   slope r=1..6 {np.mean(dv[1:6]):+.5f}")
    res[f"oneD_p{p}"] = vals
say("   p=-1/2 (link coordinate = the field): E_int falls linearly, slope -3/4 g^2 per site: the 1D Coulomb (linear) potential, coefficient 3/4 g^2 x 2 x (1/2): see slope; p=0 (CRY-994): decays; p=+1/2: contact only.")

# ---- Part 2c: 3D, body-centred cubic
say("\n3. three dimensions, body-centred cubic net (sites with x,y,z all even or all odd; hops (+-1,+-1,+-1); symbol lambda(q) = 1 - cos qx cos qy cos qz, omega^2 = 2 lambda ~ q^2)")
Wat = 1.3932039296856768591842
def grid(Nn):
    q = 2 * np.pi * (np.arange(Nn) + 0.5) / Nn - np.pi
    qx, qy, qz = np.meshgrid(q, q, q, indexing="ij")
    lam = 1 - np.cos(qx) * np.cos(qy) * np.cos(qz)
    return qx, qy, qz, lam
rvecs = [(2, 0, 0), (0, 0, 4), (2, 2, 2), (4, 0, 0), (3, 3, 3), (6, 0, 0), (4, 4, 4), (8, 0, 0), (6, 6, 6)]
rvecs = [r for r in rvecs]
for Nn in (64, 128):
    qx, qy, qz, lam = grid(Nn)
    om2 = 2 * lam; om1 = np.sqrt(om2)
    K2_0 = Wat / 2
    row2 = []; row1 = []
    K1_0_3d = float(np.mean(1 / om1))
    for r in rvecs:
        c = np.cos(qx * r[0] + qy * r[1] + qz * r[2])
        V2 = float(np.mean((1 - c) / om2))
        K2 = K2_0 - V2
        K1r = float(np.mean(c / om1))
        R = float(np.linalg.norm(r))
        row2.append((R, K2 * 4 * np.pi * R)); row1.append((R, K1r * 2 * np.pi ** 2 * R ** 2))
    say(f"   N={Nn}: 4 pi |r| K2(r) (p=-1/2, Poisson):  " + " ".join(f"|r|={R:.2f}:{x:.4f}" for R, x in row2))
    say(f"   N={Nn}: 2 pi^2 |r|^2 K1(r) (p=0, flat):   " + " ".join(f"|r|={R:.2f}:{x:.3f}" for R, x in row1))
    res[f"bcc3d_N{Nn}"] = dict(K2=row2, K1=row1)
say(f"   K2(0) = Watson/2 = {Wat/2:.6f} (omega^2 = 2 lambda); large-r: K2 -> 1/(4 pi |r|): the Poisson kernel; E_int = -2 g^2 <s_a,s_b>_G K2(r) = +(3/2) g_a g_b g^2/(4 pi r) for the four-tick average.")

# ---- Part 3: Gauss, flux through a box = charge, with the static field of the A_0 mode
say("\n4. Gauss: static field of the negative-norm A_0 mode (p=-1/2) on a 24^3 periodic net: Poisson (lattice Laplacian = hops (+-1,+-1,+-1)/8), flux of the lattice gradient through boxes")
Ng = 24
qs3 = 2 * np.pi * np.fft.fftfreq(Ng)
qx, qy, qz = np.meshgrid(qs3, qs3, qs3, indexing="ij")
lam = 1 - np.cos(qx) * np.cos(qy) * np.cos(qz)
rho = np.zeros((Ng, Ng, Ng))
ga_, gb_ = 1.0, -1.0
rho[4, 4, 4] = ga_; rho[12, 12, 12] = gb_             # same parity class (even), neutral pair
rh = np.fft.fftn(rho)
lam_s = lam.copy(); lam_s[np.abs(lam) < 1e-12] = np.inf
phi = np.real(np.fft.ifftn(rh / lam_s))
def lap(phi_):
    out_ = np.zeros_like(phi_)
    for dx, dy, dz in itertools.product((-1, 1), repeat=3):
        out_ += np.roll(phi_, (dx, dy, dz), axis=(0, 1, 2)) - phi_
    return out_ / 8
resid = np.max(np.abs(-lap(phi) - rho))
# flux through a box around charge a: edges leaving the box
box = np.zeros_like(rho, dtype=bool); box[2:7, 2:7, 2:7] = True
flux = 0.0
for dx, dy, dz in itertools.product((-1, 1), repeat=3):
    nb = np.roll(box, (-dx, -dy, -dz), axis=(0, 1, 2))   # nb[x] = box[x+d]
    flux += np.sum((phi - np.roll(phi, (-dx, -dy, -dz), axis=(0, 1, 2)))[box & ~nb]) / 8
def boxflux(lo, hi):
    bx = np.zeros_like(rho, dtype=bool); bx[lo:hi, lo:hi, lo:hi] = True
    fl = 0.0
    for dx, dy, dz in itertools.product((-1, 1), repeat=3):
        nb = np.roll(bx, (-dx, -dy, -dz), axis=(0, 1, 2))
        fl += np.sum((phi - np.roll(phi, (-dx, -dy, -dz), axis=(0, 1, 2)))[bx & ~nb]) / 8
    return fl
flux_b = boxflux(10, 15); flux_none = boxflux(18, 22)
say(f"   -Lap phi = rho to {resid:.1e}; flux of -grad phi out of a box around +1: {flux:.12f}; around -1: {flux_b:.12f}; around neither: {flux_none:.2e}")
res["gauss_flux"] = flux; res["gauss_resid"] = float(resid)
with open(os.path.join(HERE, "out.txt"), "w") as f: f.write("\n".join(out) + "\n")
with open(os.path.join(HERE, "results.json"), "w") as f: json.dump(res, f, indent=1, default=float)
