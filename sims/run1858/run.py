"""Run 1858: i as the turning direction of the synchronized step. J(V) = A(-A^2)^(-1/2), A = (V - V^T)/2, for the tick-walk, the four ticks and pairs.
Setup (rings, gains) copied from run 1844 (read-only use of lib_batch9). Parts selected by env PARTS (default all). Writes only results.json here."""
import sys, os, json, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np, scipy.linalg as sla
np.set_printoptions(linewidth=200, precision=5, suppress=True)
PARTS = os.environ.get('PARTS', '1,2,3,4,5')
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
HERE = os.path.dirname(os.path.abspath(__file__))
def save():
    json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
B = BASIS_MAT12; Bt = B.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
G = G_SPLIT12
C8o = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
def beta(j): return -LINKS_INT[j] - th12
Tm = [split(refl12_root(beta(j)) @ C8o) for j in range(4)]
assert (split(T_MAT12) == Tm[0]).all()
gv = Tm[0][8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ROOTS])
RI = ROOT_INDEX
Widx = [RI[tuple(int(x) for x in (W_MAT @ np.array(r)))] for r in ROOTS]       # W as a permutation of the root list
Fv = np.array([int(np.array(r) @ C8 @ B_A) for r in ROOTS])                   # f(alpha) = <alpha, B_A>
# check T_j alpha = W alpha + g n_j, same gain for every j
for j in range(4):
    for i, r in enumerate(ROOTS):
        img = Tm[j] @ np.r_[np.array(r), np.zeros(4, dtype=np.int64)]
        exp = np.r_[W_MAT @ np.array(r), np.eye(4, dtype=np.int64)[j] * GAIN[i]]
        assert (img == exp).all()
say("setup: T_j alpha = W alpha + g(alpha) n_j for all 4 x 240 (exact); gain histogram", dict(collections.Counter(GAIN.tolist())), "; f histogram", dict(sorted(collections.Counter(Fv.tolist()).items())))
# 30 gains sum to -f
def orbit(i):
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    return o
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = orbit(i); seen |= set(o); rings.append(o)
say("W-cycles on the 240 roots:", len(rings), "lengths", sorted(collections.Counter(len(o) for o in rings).items()))
assert all(sum(GAIN[Widx_i] for Widx_i in [x for x in [rr for rr in range(0)]]) == 0 for _ in [0])
for o in rings:
    L = len(o); s30 = sum(GAIN[o[t % L]] for t in range(30)); assert s30 == -Fv[o[0]], (s30, Fv[o[0]])
say("sum of 30 gains along each ring = -f (exact, all 23 rings)")

# ======================= common tools
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
Cn = 0.5 * np.ones((4, 4)) - np.eye(4)            # coin C = J/2 - 1: +1 on N = (1,1,1,1), -1 on space (run 1844)
def realify(U): return np.block([[U.real, -U.imag], [U.imag, U.real]])
def Jof(V, tol=1e-6):
    """J = A (-A^2)^(-1/2), A = (V - V^T)/2 (CRY-860); pseudo-inverse on the part where V = +-1. Returns J, number of undefined dims."""
    A = (V - V.T) / 2; w, Q = np.linalg.eigh(-A @ A); s = np.sqrt(np.clip(w, 0, None)); keep = s > tol
    P = (Q[:, keep] * (1 / s[keep])) @ Q[:, keep].T
    return A @ P, int((~keep).sum())
def cplx(Jr):
    n = Jr.shape[0] // 2; return Jr[:n, :n] + 1j * Jr[n:, :n]       # complex form of a real operator that commutes with I_R
def sgn_sin(U):
    """S = sign(sin phase) on each eigenvector of the unitary U (complex Schur: U normal). Returns S, phases."""
    T, Z = sla.schur(U, output='complex'); ph = np.angle(np.diag(T))
    sg = np.sign(np.sin(ph)); sg[np.abs(np.sin(ph)) < 1e-6] = 0
    return (Z * sg) @ Z.conj().T, ph
def ring_U(o, q):
    L = len(o); th = sv @ np.asarray(q, float); U = np.zeros((4 * L, 4 * L), complex)
    for a in range(L):
        b = (a + 1) % L; U[4 * b:4 * b + 4, 4 * a:4 * a + 4] = np.diag(np.exp(1j * GAIN[o[a]] * th)) @ Cn
    return U
def cyc(L):
    W = np.zeros((L, L)); 
    for a in range(L): W[(a + 1) % L, a] = 1
    return W
def Tj_ring(o, q, j):
    L = len(o); th = (sv @ np.asarray(q, float))[j]; T = np.zeros((L, L), complex)
    for a in range(L): T[(a + 1) % L, a] = np.exp(1j * GAIN[o[a]] * th)
    return T
def nrm(M): return float(np.abs(M).max())
neg_ring = lambda o: [NEG_IDX[x] for x in o]

# ======================= PART 1
if '1' in PARTS:
    say("\n==== PART 1: one walker, the tick-walk over the reals")
    R1 = {}
    # --- 1a. k = 0
    rows = []
    for ri, o in enumerate(rings):
        L = len(o); U0 = ring_U(o, np.zeros(3)); V = realify(U0)
        J, und = Jof(V); JW, undW = Jof(cyc(L)); Jk = np.kron(JW, Cn)
        Jexp = np.block([[Jk, np.zeros_like(Jk)], [np.zeros_like(Jk), Jk]])
        # expected undefined complex dims: 4 (m = 0) (+4 if L even: m = L/2)
        exp_und = 2 * (4 + (4 if L % 2 == 0 else 0))
        ev = np.linalg.eigvals(JW); npos = int(np.sum(ev.imag > 0.5)); nneg = int(np.sum(ev.imag < -0.5))
        ms = np.arange(L); cnt_pos = int(np.sum(np.sin(2 * np.pi * ms / L) > 1e-9))
        rows.append(dict(ring=ri, L=L, res_J_vs_JW_x_C=nrm(J - Jexp), undefined_real_dims=und, expected_undefined=exp_und,
                         JW_pm_i_counts=[npos, nneg], JW_sq_plus_1_on_defined=nrm((JW @ JW + np.eye(L))[:, :]) if undW == 0 else None,
                         undefW=undW))
    say("1a. k = 0: J(V) = J_W (x) C (blockwise on Re, Im): max residual over 23 rings", max(r['res_J_vs_JW_x_C'] for r in rows),
        "; undefined real dims equal 2(4 + 4[L even]) on every ring:", all(r['undefined_real_dims'] == r['expected_undefined'] for r in rows),
        "; J_W has i sign(sin 2 pi m/L): #(+i) = #{m: sin>0} on every ring:", all(r['JW_pm_i_counts'][0] == int(np.sum(np.sin(2*np.pi*np.arange(r['L'])/r['L']) > 1e-9)) for r in rows))
    R1['a_k0'] = rows
    # --- 1b. k != 0
    q0 = np.array([0.31, -0.52, 0.17]); rows = []
    for ri, o in enumerate(rings):
        L = len(o); U = ring_U(o, q0); V = realify(U); J, und = Jof(V); S, ph = sgn_sin(U); Jc = realify(1j * S)
        on = neg_ring(o); Un = ring_U(on, q0); Vn = realify(Un); Jn, undn = Jof(Vn); Rr = np.diag(np.r_[np.ones(4 * L), -np.ones(4 * L)])
        Um = ring_U(o, -q0); Jm, undm = Jof(realify(Um))
        Sn, phn = sgn_sin(Un)
        rows.append(dict(ring=ri, L=L, G_ring=int(sum(GAIN[x] for x in o)), undefined=und, J2_projector_resid=nrm(J @ J @ J @ J + J @ J), trace_minusJ2=float(-np.trace(J @ J)), commute_V=nrm(J @ V - V @ J),
                         J_minus_I_sgnsin=nrm(J - Jc), J_plus_I_sgnsin=nrm(J + Jc),
                         neg_ring_is_conj=nrm(Un - U.conj()), minus_q_is_conj=nrm(Um - U.conj()),
                         Jneg_vs_RJR=nrm(Jn - Rr @ J @ Rr), Jminusq_vs_RJR=nrm(Jm - Rr @ J @ Rr),
                         n_pos_bands=int((ph > 0).sum()), n_neg_bands=int((ph < 0).sum()), n_pos_bands_of_minus_alpha=int((phn > 0).sum()),
                         phases_neg_equal_minus=float(np.abs(np.sort(phn) + np.sort(ph)[::-1]).max()),
                         n_positive_phase_beyond_halfpi=int((ph > np.pi / 2).sum())))
    R1['b_generic'] = rows
    say("1b. generic q: undefined dims", set(r['undefined'] for r in rows), "; J^2+1 max", max(r['J2_projector_resid'] for r in rows), '(J^2 = -P, P the projector on the defined part; trace(-J^2) = 8L - undefined: ', all(abs(r['trace_minusJ2'] - (8*r['L'] - r['undefined'])) < 1e-6 for r in rows), ')',
        "; [J,V] max", max(r['commute_V'] for r in rows), "; J - I_R sgn(sin phase) max", max(r['J_minus_I_sgnsin'] for r in rows),
        ")")
    say("   label -> opposite: U_{-a}(q) = conj U_a(q): max", max(r['neg_ring_is_conj'] for r in rows), "; U_a(-q) = conj U_a(q): max", max(r['minus_q_is_conj'] for r in rows),
        "; J_{-a}(q) = R J_a(q) R max", max(r['Jneg_vs_RJR'] for r in rows), "; J_a(-q) = R J_a(q) R max", max(r['Jminusq_vs_RJR'] for r in rows),
        "; phases of (-a,q) = - phases of (a,q) max", max(r['phases_neg_equal_minus'] for r in rows),
        "; #positive bands of -a = #negative bands of a (rings with no undefined band):", all(r['n_pos_bands_of_minus_alpha'] == r['n_neg_bands'] for r in rows if r['undefined'] == 0),
        "; rings with undefined bands at generic q:", [r['ring'] for r in rows if r['undefined']], "ring gain sums G there:", [r['G_ring'] for r in rows if r['undefined']], "; G of the other rings:", sorted(set(r['G_ring'] for r in rows if not r['undefined'])))
    # --- scan: sign pattern vs |q| for one ring: does J lose the pattern at the zone edge (aliasing)?
    o = rings[[len(x) for x in rings].index(5)]
    scan = []
    for lam in (0.01, 0.05, 0.2, 0.5, 1.0, 2.0, 3.0):
        U = ring_U(o, lam * np.array([1, 0.4, -0.3])); S, ph = sgn_sin(U)
        scan.append((lam, int((ph > 0).sum()), int((ph < 0).sum()), float(np.max(np.abs(ph)))))
    R1['band_sign_scan_L5_ring'] = scan
    say("   (lam, #phase>0, #phase<0, max|phase|) on a ring of length 5 (20 bands):", scan)
    RES['part1'] = R1; save()

# --- 1c. the combined step (lib96/lib1659), over the reals as the Bell section uses it
if '1' in PARTS:
    sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
    import lib96 as L96, lib1659 as LB
    import importlib.util as _iu
    _sp = _iu.spec_from_file_location('tower1790', '<local-path>'); TW = _iu.module_from_spec(_sp); _sp.loader.exec_module(TW)
    R1c = {}
    def polar(A, tol=1e-6):
        w, Q = np.linalg.eigh(-A @ A); s_ = np.sqrt(np.clip(w, 0, None)); keep = s_ > tol
        return A @ ((Q[:, keep] * (1 / s_[keep])) @ Q[:, keep].T), int((~keep).sum())
    for nm, k in (("k=0", np.zeros(3)), ("k=(0.4,0.3,0.2)", np.array([0.4, 0.3, 0.2])), ("k=(1,0,0)", np.array([1.0, 0, 0]))):
        V = np.real(L96.Vst(k)); J, und = Jof(V); VRm = np.real(L96.VR(k)); JR_, undR = Jof(VRm)
        R1c[nm] = dict(undefined_L=und, undefined_R=undR, J2_proj=nrm(J @ J @ J @ J + J @ J), commutes_V=nrm(J @ V - V @ J),
                       J_vs_JL_helicity=nrm(J - TW.JL), J_vs_minusJL=nrm(J + TW.JL), comm_with_JL=nrm(J @ TW.JL - TW.JL @ J),
                       phases=[float(x) for x in np.sort(np.angle(np.linalg.eigvals(V)))],
                       Z_J_anticomm=nrm(TW.Zfb @ J + J @ TW.Zfb), Z_J_comm=nrm(TW.Zfb @ J - J @ TW.Zfb))
        say("1c.", nm, {kk: (round(v, 6) if isinstance(v, float) else v) for kk, v in R1c[nm].items() if kk != 'phases'}, "phases", np.round(R1c[nm]['phases'], 4))
    # the tick's bit as the hop (run 1845), one hand: per tick and per day
    lam = 0.02; qv = lam * np.array([1, 0.6, -0.4]) / np.linalg.norm([1, 0.6, -0.4]); rows = []
    X = np.zeros((8, 8)); K = sum(qv[a] * LB.L[a] for a in range(3)); X = LB.blk(K / 2, K / 2); S8 = LB.S8
    for ri, o in enumerate(rings):
        L = len(o); g = [int(GAIN[o[t % L]]) for t in range(30)]
        D = np.eye(8)
        for t in range(30): D = (LB.Rev @ LB.blk(LB.A_(g[t] * qv, LB.L), LB.B_(g[t] * qv, LB.L)) @ LB.S8) @ D
        Jd, und = Jof(D); A_ = sum(g[1::2]); B_ = sum(g[0::2])
        # first-order: D ~ exp(A X + B S X S) with X real antisym; the quarter turn of that generator
        G1 = A_ * X + B_ * S8 @ X @ S8; Pg, undg = polar(G1)
        rows.append(dict(ring=ri, L=L, f=int(Fv[o[0]]), A=int(A_), B=int(B_), undefined_day=und, res_J_vs_polar_first_order=nrm(Jd - Pg), res_vs_neg=nrm(Jd + Pg), undefined_first_order=undg,
                         commutes_D=nrm(Jd @ D - D @ Jd), J2_proj=nrm(Jd @ Jd @ Jd @ Jd + Jd @ Jd)))
    R1c['day_per_ring'] = rows
    say("1c. day on the combined step (one hand, 8 real dims) with the tick's bit as hop, q = 0.02 |dir|: per ring undefined dims:", [r['undefined_day'] for r in rows])
    say("    J(day) vs quarter turn of the first-order generator A X + B S X S: residuals (min over sign) max over rings with the same undefined count:",
        max(min(r['res_J_vs_polar_first_order'], r['res_vs_neg']) for r in rows if r['undefined_day'] == r['undefined_first_order']), "; rings where they differ in undefined count:", [r['ring'] for r in rows if r['undefined_day'] != r['undefined_first_order']])
    RES['part1c'] = R1c; save()

# --- 1c'. the combined step with the tick as the label turn: V(q) = sum_a |W alpha_a><alpha_a| (x) U_hand(g_a, q)  (real, 8L dims)
if '1' in PARTS:
    def Uh(g, q): return LB.Rev @ LB.blk(LB.A_(g * q, LB.L), LB.B_(g * q, LB.L)) @ LB.S8
    def Vcomb(o, q):
        L = len(o); V = np.zeros((8 * L, 8 * L))
        for a in range(L):
            b = (a + 1) % L; V[8 * b:8 * b + 8, 8 * a:8 * a + 8] = Uh(int(GAIN[o[a]]), q)
        return V
    RS8 = LB.Rev @ LB.S8; rows = []
    for ri, o in enumerate(rings):
        L = len(o); V0 = Vcomb(o, np.zeros(3)); J0, u0 = Jof(V0); JW, _ = Jof(cyc(L))
        Vq = Vcomb(o, np.array([0.21, -0.17, 0.12])); Jq, uq = Jof(Vq)
        # small q: how far is J(V(q)) from J(V(0)) restricted: compare on the defined part of V(0)
        P0 = -J0 @ J0
        eps = []
        for lam in (1e-3, 1e-2, 1e-1):
            Vl = Vcomb(o, lam * np.array([0.6, -0.5, 0.62])); Jl, ul = Jof(Vl); eps.append((lam, ul, nrm(P0 @ (Jl - J0) @ P0)))
        rows.append(dict(ring=ri, L=L, res_J0_vs_JW_x_RevS8=nrm(J0 - np.kron(JW, RS8)), undefined_at_rest=u0, undefined_at_q=uq, J2_proj_q=nrm(Jq @ Jq @ Jq @ Jq + Jq @ Jq),
                         commutes_q=nrm(Jq @ Vq - Vq @ Jq), small_q_defect=eps))
    RES['part1c_ring'] = rows
    say("1c'. combined step with the tick as label turn: at rest J(V) = J_W (x) (Rev S8) exactly: max residual", max(r['res_J0_vs_JW_x_RevS8'] for r in rows),
        "; undefined at rest (real dims) per ring:", sorted(set(r['undefined_at_rest'] for r in rows)), "; at generic q:", sorted(set(r['undefined_at_q'] for r in rows)),
        "; J^2 = -P at q:", max(r['J2_proj_q'] for r in rows), "; [J,V]:", max(r['commutes_q'] for r in rows))
    say("    small-q defect of J(V(q)) from J(V(0)) on V(0)'s defined part (ring 8, L=5):", rows[8]['small_q_defect'])
    save()

# ======================= PART 2: four ticks, four units
if '2' in PARTS:
    say("\n==== PART 2: the four per-link ticks T_j(q) = diag(e^{i g theta_j}) W on a ring; J_j = J(T_j over the reals)")
    R2 = {}
    def alg_dim(mats, cap=120):
        """real dimension of the real algebra generated by complex matrices (rank of the span, closed under products)."""
        n = mats[0].shape[0]
        def vec(M): return np.r_[M.real.ravel(), M.imag.ravel()]
        def unvec(v): return v[:n * n].reshape(n, n) + 1j * v[n * n:].reshape(n, n)
        def span(Ml):
            A = np.array([vec(M) for M in Ml]); u, sv_, vt = np.linalg.svd(A, full_matrices=False); r = int((sv_ > 1e-8 * sv_[0]).sum())
            return [unvec(v) for v in vt[:r]]
        B = span([np.eye(n, dtype=complex)] + list(mats))
        while True:
            P = span(B + [a @ b for a in B for b in B])
            if len(P) == len(B) or len(P) > cap: return len(P)
            B = P
    dir0 = np.array([0.6, 0.5, 0.62]); dir0 /= np.linalg.norm(dir0)
    def Js_of(o, q):
        L = len(o); Ms = []; unds = []
        for j in range(4):
            Jr, und = Jof(realify(Tj_ring(o, q, j))); Ms.append(cplx(Jr)); unds.append(und)
        return Ms, unds
    out = []
    for ri in [8, 9, 12, 2, 13, 0]:
        o = rings[ri]; L = len(o); G_ring = int(sum(GAIN[x] for x in o)); rowr = dict(ring=ri, L=L, G_ring=G_ring, scan=[])
        for lam in (1e-3, 1e-2, 1e-1, 0.3, 1.0):
            q = lam * dir0; Ms, und = Js_of(o, q)
            JW0, _ = Jof(cyc(L)); P0 = -JW0 @ JW0     # projector on the modes the tick defines at rest (m != 0 [, L/2])
            d_ij = max(nrm(Ms[i] - Ms[j]) for i in range(4) for j in range(i + 1, 4))
            anti = max(nrm(Ms[i] @ Ms[j] + Ms[j] @ Ms[i] + 2 * np.eye(L)) for i in range(4) for j in range(i + 1, 4))
            comm = max(nrm(Ms[i] @ Ms[j] - Ms[j] @ Ms[i]) for i in range(4) for j in range(i + 1, 4))
            sq = max(nrm(M @ M + np.eye(L)) for M in Ms)
            d_def = max(nrm(P0 @ (Ms[i] - Ms[j]) @ P0) for i in range(4) for j in range(i + 1, 4))
            rowr['scan'].append(dict(lam=lam, undefined=und, max_dJ=d_ij, max_dJ_on_modes_defined_at_rest=d_def, anticomm_plus2=anti, comm=comm, J2_plus1=sq))
        q = 0.3 * dir0; Ms, und = Js_of(o, q)
        rowr['algebra_real_dim_lam0.3'] = alg_dim(Ms) if L <= 6 else None; rowr['M_L(C)_real_dim'] = 2 * L * L
        rowr['span_dim_of_J_j'] = int(np.linalg.matrix_rank(np.array([np.r_[M.real.ravel(), M.imag.ravel()] for M in Ms]), tol=1e-9))
        # all four J_j conjugate (spectrum): +i count each
        rowr['plus_i_counts'] = [int(np.sum(np.linalg.eigvals(M).imag > 0.5)) for M in Ms]
        out.append(rowr)
        sl = [(s['lam'], s['max_dJ']) for s in rowr['scan']]
        sd = [(s['lam'], s['max_dJ_on_modes_defined_at_rest']) for s in rowr['scan']]
        rowr['dJ_def_slope'] = float(np.polyfit(np.log([a for a, b in sd[:3]]), np.log([max(b, 1e-300) for a, b in sd[:3]]), 1)[0])
        # modes lifted by momentum: the four link modes of m = 0: phases near 0 / pi, scaled by 1/lam
        lam_ = 1e-3; U_ = ring_U(o, lam_ * dir0); ph_ = np.angle(np.linalg.eigvals(U_))
        near0 = np.sort(ph_[np.abs(ph_) < 0.05] / lam_); nearpi = np.sort(((ph_[np.abs(np.abs(ph_) - np.pi) < 0.05]) - np.sign(ph_[np.abs(np.abs(ph_) - np.pi) < 0.05]) * np.pi) / lam_)
        th_ = sv @ dir0; Pspace = np.eye(4) - np.ones((4, 4)) / 4; pred = np.sort(np.linalg.eigvalsh(Pspace @ np.diag(th_) @ Pspace)[1:]) * G_ring / L
        rowr['m0_phases_near0_over_lam'] = near0.tolist(); rowr['m0_phases_nearpi_minus_pi_over_lam'] = nearpi.tolist(); rowr['pred_space_modes_G_over_L_spec_P_Theta_P'] = pred.tolist()
        rowr['sign_theta_j'] = np.sign(th_).tolist()
        slope = float(np.polyfit(np.log([s['lam'] for s in rowr['scan'][:3]]), np.log([s['max_dJ'] for s in rowr['scan'][:3]]), 1)[0])
        rowr['dJ_slope_small_lam'] = slope
        say(f"ring {ri} (L={L}, ring gain sum {G_ring}): max||J_i - J_j|| vs lam:", [(a, f'{b:.2e}') for a, b in sl], f"; on the modes defined at rest: {[f'{b:.1e}' for a, b in sd]}, slope {rowr['dJ_def_slope']:.3f}; lifted m=0 modes (phase/lam near 0, near pi): {np.round(near0,4).tolist()}, {np.round(nearpi,4).tolist()} predicted space modes (G/L) spec(P Theta P) {np.round(pred,4).tolist()}; sign theta_j {rowr['sign_theta_j']}; log-slope {slope:.3f}; ||{{J_i,J_j}}+2|| at lam 1e-2:",
            f"{rowr['scan'][1]['anticomm_plus2']:.2e}", "; ||[J_i,J_j]|| 1e-2:", f"{rowr['scan'][1]['comm']:.2e}", "; algebra real dim at lam 0.3:", rowr['algebra_real_dim_lam0.3'], "of M_L(C)", 2 * L * L,
            "; span of the four J_j:", rowr['span_dim_of_J_j'], "; undefined", rowr['scan'][2]['undefined'])
    R2['rings'] = out
    # democratic step J against the J_j
    dem = []
    for ri in [8, 9, 2, 13, 0, 6]:
        o = rings[ri]; L = len(o)
        for lam in (1e-3, 1e-2, 1e-1, 0.3):
            q = lam * dir0; U = ring_U(o, q); Jr, und = Jof(realify(U)); Md = cplx(Jr)
            Ms, _ = Js_of(o, q)
            Mplus = sum(np.kron(Ms[j], np.diag(np.eye(4)[j])) for j in range(4)); Ct = np.kron(np.eye(L), Cn)
            # check U = (+_j T_j)(1 x C)
            BD = sum(np.kron(Tj_ring(o, q, j), np.diag(np.eye(4)[j])) for j in range(4)); chkU = nrm(BD @ Ct - U)
            Ap = (Mplus @ Ct + Ct @ Mplus) / 2          # anti-Hermitian part of (+J_j) C
            Hh = -1j * Ap; w_, Q_ = np.linalg.eigh(Hh); s_ = np.sign(w_) * (np.abs(w_) > 1e-6); Pa = 1j * (Q_ * s_) @ Q_.conj().T
            Mbar = sum(Ms) / 4; Hh2 = -1j * np.kron(Mbar, Cn); w2, Q2 = np.linalg.eigh(Hh2); s2 = np.sign(w2) * (np.abs(w2) > 1e-6); Pm = 1j * (Q2 * s2) @ Q2.conj().T
            M0 = np.kron(Ms[0], Cn)
            JW0, _ = Jof(cyc(L)); Pd = np.kron(-JW0 @ JW0, np.eye(4))
            dem.append(dict(ring=ri, lam=lam, undefined=und, tick_walk_is_sum_Tj_times_C=chkU, res_polar_of_anticomm=nrm(Md - Pa), res_polar_of_mean_J_x_C=nrm(Md - Pm), def_res_anticomm=nrm(Pd @ (Md - Pa) @ Pd), def_res_mean=nrm(Pd @ (Md - Pm) @ Pd), def_res_J1C=nrm(Pd @ (Md - M0) @ Pd),
                            res_J_1_x_C=nrm(Md - M0), res_JW_x_C_at_rest=None))
    R2['democratic'] = dem
    for ri in [8, 9, 2, 13, 0, 6]:
        sel = [d for d in dem if d['ring'] == ri]
        say(f"democratic, ring {ri}: lam {[d['lam'] for d in sel]}; U = (+T_j)(1xC) residual {max(d['tick_walk_is_sum_Tj_times_C'] for d in sel):.1e}; ||J(V) - polar({{+J_j, C}}/2)||", [f"{d['res_polar_of_anticomm']:.1e}" for d in sel],
            "; ||J(V) - polar(mean J_j x C)||", [f"{d['res_polar_of_mean_J_x_C']:.1e}" for d in sel], "; ||J(V) - J_1 x C||", [f"{d['res_J_1_x_C']:.1e}" for d in sel], "undef", [d['undefined'] for d in sel],
            "\n      on the modes defined at rest: anticomm", [f"{d['def_res_anticomm']:.1e}" for d in sel], "mean", [f"{d['def_res_mean']:.1e}" for d in sel], "J_1 x C", [f"{d['def_res_J1C']:.1e}" for d in sel])
    RES['part2'] = R2; save()

# ======================= PART 3: two walkers (and four): J_tot from the total step; the real-against-complex test
if '3' in PARTS:
    say("\n==== PART 3: pairs")
    R3 = {}
    sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
    import renou as RN
    import importlib.util as _iu
    _sp = _iu.spec_from_file_location('tower1790', '<local-path>'); TW = _iu.module_from_spec(_sp); _sp.loader.exec_module(TW)
    # ---------- 3a. structure of J(V x V) for one walker V (tick-walk ring, real form), exact residuals by sector
    def pair_structure(V, label):
        n = V.shape[0]; J, und = Jof(V); I = np.eye(n); VV = np.kron(V, V); Jt, undt = Jof(VV)
        J1 = np.kron(J, I); J2 = np.kron(I, J)
        w, Q = np.linalg.eigh((V + V.T) / 2); th = np.arccos(np.clip(w, -1, 1)); Th = (Q * th) @ Q.T       # |frequency| operator in [0, pi]
        D = np.kron(Th, I) + np.kron(I, Th); E = np.kron(Th, I) - np.kron(I, Th)
        wd, Qd = np.linalg.eigh(D); wE, QE = np.linalg.eigh(E)
        Pdef = (-J1 @ J1) @ (-J2 @ J2); Pid = (np.eye(n * n) - J1 @ J2) / 2 @ Pdef; Pot = (np.eye(n * n) + J1 @ J2) / 2 @ Pdef
        Pl = (Qd * (wd < np.pi - 1e-6)) @ Qd.T; Pg = (Qd * (wd > np.pi + 1e-6)) @ Qd.T
        sE = (QE * (np.sign(wE) * (np.abs(wE) > 1e-6))) @ QE.T
        r = dict(label=label, n=n, undefined_one=und, undefined_total=undt, trace_Pid=float(np.trace(Pid)), trace_Pot=float(np.trace(Pot)), n2_over_2=n * n / 2,
                 Jtot_sq_proj=nrm(Jt @ Jt @ Jt @ Jt + Jt @ Jt), Jtot_commutes_VV=nrm(Jt @ VV - VV @ Jt),
                 J1_equals_J2_on_Pid=nrm((J1 - J2) @ Pid), J1_equals_minus_J2_on_Pot=nrm((J1 + J2) @ Pot),
                 dim_Pid_lt=float(np.trace(Pid @ Pl)), dim_Pid_gt=float(np.trace(Pid @ Pg)),
                 res_id_lt=nrm((Jt - J1) @ Pid @ Pl), res_id_gt=nrm((Jt + J1) @ Pid @ Pg), res_ot_sgn=nrm((Jt - sE @ J1) @ Pot))
        return r
    ring = rings[8]; Lr = len(ring)
    for nm, q in (("ring 8 (L=5) q = (0.31,-0.52,0.17)", np.array([0.31, -0.52, 0.17])), ("ring 8 small q = 0.05(1,.4,-.3)", 0.05 * np.array([1, 0.4, -0.3]))):
        V = realify(ring_U(ring, q)); r = pair_structure(V, nm); R3.setdefault('pair_structure', []).append(r)
        say("3a.", nm, {k: (round(v, 3) if isinstance(v, float) and abs(v) > 1e-3 else (f"{v:.1e}" if isinstance(v, float) else v)) for k, v in r.items() if k != 'label'})
    RES['part3'] = R3; save()

if '3' in PARTS:
    # ---------- 3b. the walker: the light band of the walk on a cube axis (CRY-875): a real 4-dim band E = C^2 for J(V)
    import lib96 as L96
    kx = 1.0; V8 = np.real(L96.Vst(np.array([kx, 0, 0]))); J8, und8 = Jof(V8)
    Cc = (V8 + V8.T) / 2; wc, Uc = np.linalg.eigh(Cc); Eb = Uc[:, np.abs(wc - np.cos(kx / 2)) < 1e-7]
    JE = Eb.T @ J8 @ Eb; VE = Eb.T @ V8 @ Eb
    say("3b. light band E of V*(k), k = (1,0,0): real dim", Eb.shape[1], "; invariant under V:", nrm(V8 @ Eb - Eb @ VE), "; J(V) preserves E:", nrm(J8 @ Eb - Eb @ JE), "; J_E^2 + 1:", nrm(JE @ JE + np.eye(4)),
        "; V_E = cos w + J sin w (w = 0.5):", nrm(VE - (np.cos(0.5) * np.eye(4) + np.sin(0.5) * JE)))
    sig_ = [Eb.T @ TW.D2(R_, R_) @ Eb for R_ in (TW.Rx, TW.Ry, TW.Rz)]; sig_ = [-JE @ s_ for s_ in sig_]
    pauli_ok = dict(sq=max(nrm(s_ @ s_ - np.eye(4)) for s_ in sig_), sym=max(nrm(s_ - s_.T) for s_ in sig_), anti=max(nrm(sig_[a] @ sig_[b] + sig_[b] @ sig_[a]) for a in range(3) for b in range(a + 1, 3)),
                    Jlin=max(nrm(s_ @ JE - JE @ s_) for s_ in sig_), xy_eq_Jz=nrm(sig_[0] @ sig_[1] - JE @ sig_[2]))
    say("   sigma_a = -J D2(R_a,R_a)|_E:", {k: f"{v:.1e}" for k, v in pauli_ok.items()})
    # complex basis of E: x0 a +1 vector of sigma_z, x1 = sigma_x x0; iota: C^2 -> E, (a,b) -> Re a x0 + Im a J x0 + Re b x1 + Im b J x1
    wz, Uz = np.linalg.eigh(sig_[2]); x0 = Uz[:, wz > 0][:, 0]; x1 = sig_[0] @ x0
    iota = np.column_stack([x0, x1, JE @ x0, JE @ x1]); say("   iota orthogonal:", nrm(iota.T @ iota - np.eye(4)), "; iota^-1 J iota = I_R:", nrm(iota.T @ JE @ iota - np.block([[np.zeros((2, 2)), -np.eye(2)], [np.eye(2), np.zeros((2, 2))]])))
    Zc = np.diag([1., -1.]).astype(complex); Xc = np.array([[0, 1], [1, 0]], complex); Yc = np.array([[0, -1j], [1j, 0]])
    realop = lambda S: iota @ realify(S) @ iota.T
    say("   realised Pauli: Z, X equal sigma_z, sigma_x:", nrm(realop(Zc) - sig_[2]), nrm(realop(Xc) - sig_[0]), "; Y equals +-sigma_y:", nrm(realop(Yc) - sig_[1]), nrm(realop(Yc) + sig_[1]))
    # ---------- n-walker embedding of the complex tensor product into the real one via the shared quarter turn
    def make_embedding(n):
        Js = []; I4 = np.eye(4)
        for a in range(n):
            ops = [I4] * n; ops[a] = JE; M = ops[0]
            for X in ops[1:]: M = np.kron(M, X)
            Js.append(M)
        VVn = VE
        for _ in range(n - 1): VVn = np.kron(VVn, VE)
        Jt, undt = Jof(VVn)
        N = 4 ** n; P = np.eye(N)
        for a in range(n):
            for b in range(a + 1, n): P = P @ (np.eye(N) - Js[a] @ Js[b]) / 2
        basis = [x0, x1]; cols = []; colsi = []
        import itertools as _it
        for s in _it.product(range(2), repeat=n):
            Z = basis[s[0]]
            for a in s[1:]: Z = np.kron(Z, basis[a])
            cols.append(P @ Z); colsi.append(Js[0] @ P @ Z)
        Em = np.column_stack(cols + colsi) * np.sqrt(2 ** (n - 1))
        return dict(E=Em, P=P, Js=Js, Jt=Jt, undt=undt, VVn=VVn)
    EM = {n: make_embedding(n) for n in (2, 4)}
    for n in (2, 4):
        e = EM[n]; N = 2 ** n; Em = e['E']; IR = np.block([[np.zeros((N, N)), -np.eye(N)], [np.eye(N), np.zeros((N, N))]])
        r = dict(n=n, isometry=nrm(Em.T @ Em - np.eye(2 * N)), Jtot_undefined=e['undt'], Jtot_Em_eq_Em_IR=nrm(e['Jt'] @ Em - Em @ IR), J1_Em_eq_Em_IR=nrm(e['Js'][0] @ Em - Em @ IR), dim_shared_sector_real=float(np.trace(e['P'])), real_dim_all=4 ** n, complex_dim_x2=2 * 2 ** n)
        R3.setdefault('embedding', []).append(r)
        say(f"3b. n = {n} walkers on E: shared-sector real dim {r['dim_shared_sector_real']:.0f} of {4**n} (= 2 x 2^n = {2*2**n}); embedding of C^(2^n) isometric {r['isometry']:.1e}; J_tot(V^(x{n})) defined except {r['Jtot_undefined']} dims; J_tot Em = Em i: {r['Jtot_Em_eq_Em_IR']:.1e}; J_1 Em = Em i: {r['J1_Em_eq_Em_IR']:.1e}; total phase {n}*0.5 = {n*0.5} < pi")
    RES['part3'] = R3; save()

if '3' in PARTS:
    # ---------- 3c. the three values of the three-party (entanglement swapping) functional
    # settings: Alice Z, X, Y; Charlie (P +- Q)/sqrt2 for the pairs of RN.PAIRS; Bob: Bell measurement on (B1, B2) from X^b1 Z^b2 on the Bell state
    rng = np.random.default_rng(5)
    Em2, Em4 = EM[2]['E'], EM[4]['E']
    PAu = [Zc, Xc, Yc]
    A_real = [realop(S) for S in PAu]
    C_real = []
    for (p, q_) in RN.PAIRS: C_real += [(A_real[p] + A_real[q_]) / np.sqrt(2), (A_real[p] - A_real[q_]) / np.sqrt(2)]
    phip = np.array([1, 0, 0, 1], complex) / np.sqrt(2)                      # (|00> + |11>)/sqrt2 on C^2 (x)_C C^2
    def realvec(v): return np.r_[v.real, v.imag]
    pair_real = Em2 @ realvec(phip)                                         # real state in R^4 (x) R^4, shared sector
    phi_pair = pair_real.reshape(4, 4)
    v4 = np.kron(phip, phip); Phi_all = (Em4 @ realvec(v4)).reshape(4, 4, 4, 4)                # shared i for all four walkers (index A, B1, B2, C)
    Phi_R = np.einsum('ab,cd->abcd', phi_pair, phi_pair)                                          # independent sources: real product of two identified pairs
    PallPhiR = (EM[4]['P'] @ Phi_R.reshape(-1)); nP = np.linalg.norm(PallPhiR)
    say("3c. real product of two shared-sector pairs: weight in the all-four shared sector", float(nP ** 2), "(expected 1/2); P_all Phi_R / norm equals the embedded complex product state (up to sign):",
        min(nrm(PallPhiR / nP - Phi_all.reshape(-1)), nrm(PallPhiR / nP + Phi_all.reshape(-1))))
    def bob_proj(rest_to0=True):
        Pis = []
        for (b1, b2) in RN.BS:
            Op = np.linalg.matrix_power(Xc, b1) @ np.linalg.matrix_power(Zc, b2)
            v = np.kron(Op, np.eye(2)) @ phip; Pc = np.outer(v, v.conj()); Pis.append(Em2 @ realify(Pc) @ Em2.T)
        rest = np.eye(16) - sum(Pis)
        if rest_to0: Pis[0] = Pis[0] + rest
        return Pis
    def T_of(Phi, A, C, Pi):
        return float(np.real(sum(RN._T_term(Phi, RN.G_AC(A, C, b).reshape(4, 4, 4, 4), Pi[k].reshape(4, 4, 4, 4)) for k, b in enumerate(RN.BS))))
    PiB = bob_proj(True); PiBn = bob_proj(False)
    chk_proj = nrm(sum(PiBn) - Em2 @ Em2.T)
    T_shared = T_of(Phi_all, A_real, C_real, PiB)
    T_indep = T_of(Phi_R, A_real, C_real, PiB)
    say(f"   (iii) shared J_tot sector, J_tot-linear Pauli settings, Bell measurement: T = {T_shared:.9f}   (6 sqrt2 = {6*np.sqrt(2):.9f}); Bell projectors sum to the sector projector {chk_proj:.1e}")
    say(f"   (ii-a) independent sources (real product of two identified pairs), same settings, Bell measurement, rest of Bob's space to outcome 0: T = {T_indep:.9f}   (3 sqrt2 = {3*np.sqrt(2):.9f})")
    # all observables J_tot-linear? commute with J_a for the walker they act on
    say("   observables commute with J of their walker:", max(nrm(a_ @ JE - JE @ a_) for a_ in A_real + C_real))
    # (ii-b) Bob optimised over real projective measurements, Alice and Charlie as above, states fixed
    best_b = -1
    for ranks in (None, [2, 2, 6, 6], [3, 3, 5, 5], [4, 4, 4, 4]):
        for _ in range(8):
            v, _s = RN.seesaw((4, 4, 4, 4), rng, cplx=False, rounds=300, fix_states=(phi_pair, phi_pair), fix_obs={'A', 'C'}, ranks=ranks, init_A=A_real, init_C=C_real)
            best_b = max(best_b, v)
    say(f"   (ii-b) independent sources, Alice and Charlie as above, Bob any real projective (see-saw): T = {best_b:.9f}   (4 sqrt2 = {4*np.sqrt(2):.9f})")
    # (ii-c) full real see-saw on the independent sources' states (per-walker i's, one pair each)
    best_c = -1; t0 = time.time()
    for ranks in (None, [2, 2, 6, 6], [1, 3, 5, 7]):
        for _ in range(50):
            v, _s = RN.seesaw((4, 4, 4, 4), rng, cplx=False, rounds=400, fix_states=(phi_pair, phi_pair), ranks=ranks); best_c = max(best_c, v)
    say(f"   (ii-c) independent sources, everything else real (see-saw, 150 restarts, {time.time()-t0:.0f}s): best T = {best_c:.9f}   (4 sqrt3 = {4*np.sqrt(3):.9f}; run 1790's best 6.928203230)")
    # (i) no complex structure at all: real quantum theory with free states: dims (2,2,2,2) rebits and (4,4,4,4)
    best_i2 = -1
    for ranks in (None, [1, 1, 1, 1]):
        for _ in range(60):
            v, _s = RN.seesaw((2, 2, 2, 2), rng, cplx=False, rounds=400, ranks=ranks); best_i2 = max(best_i2, v)
    best_i4 = -1; t0 = time.time()
    for ranks in (None, [2, 2, 6, 6], [4, 4, 4, 4]):
        for _ in range(30):
            v, _s = RN.seesaw((4, 4, 4, 4), rng, cplx=False, rounds=400, ranks=ranks); best_i4 = max(best_i4, v)
    say(f"   (i) real, no complex structure, free states and measurements: rebits (2,2,2,2): best T = {best_i2:.6f} ; dim 4 each (4,4,4,4): best T = {best_i4:.6f} ({time.time()-t0:.0f}s); 4 + 2 sqrt2 = {4+2*np.sqrt(2):.6f}; the published real bound 7.6605 is cited in CRY-866, not rederived here")
    # complex see-saw for comparison (maximum over all quantum states, CRY-866)
    best_cx = -1
    for _ in range(12):
        v, _s = RN.seesaw((2, 2, 2, 2), rng, cplx=True, rounds=400); best_cx = max(best_cx, v)
    say(f"   complex see-saw on qubits (free): best T = {best_cx:.6f}  (6 sqrt2 = {6*np.sqrt(2):.6f})")
    R3['renou'] = dict(shared_Jtot_sector=T_shared, independent_sources_J_linear_bell=T_indep, independent_bob_real=best_b, independent_full_real_seesaw=best_c, real_free_rebits=best_i2, real_free_dim4=best_i4,
                       complex_seesaw=best_cx, six_sqrt2=6 * np.sqrt(2), four_plus_two_sqrt2=4 + 2 * np.sqrt(2), four_sqrt3=4 * np.sqrt(3), three_sqrt2=3 * np.sqrt(2), four_sqrt2=4 * np.sqrt(2))
    RES['part3'] = R3; save()

# ======================= PART 4: the tick as the step on E8's 248 (lift of run 1837)
if '4' in PARTS:
    say("\n==== PART 4: tick as the step: pair of labels under W x W on the 248")
    R4 = {}
    _src = open("<local-path>").read().split("# ---- item 5a")[0]
    _g = dict(__name__='run1837exec', __file__='<local-path>')
    import contextlib, io
    with contextlib.redirect_stdout(io.StringIO()): exec(_src, _g)
    P = _g['P']; mult = _g['mult']; ad = _g['ad']; ADm = _g['ADm']
    assert len(P) >= 61 and (P[60] == np.eye(248, dtype=np.int64)).all()
    mk = np.array([mult.get(k, 0) for k in range(60)])
    say("4. spectrum of the lifted tick on the 248 (k mod 60, multiplicity):", {k: int(m) for k, m in enumerate(mk) if m}, "; sum", int(mk.sum()), "; k=0:", int(mk[0]), "k=30:", int(mk[30]), "(undefined modes", int(mk[0] + mk[30]), ")")
    sgn_k = lambda k: 0 if k % 30 == 0 else (1 if (k % 60) < 30 else -1)
    # pair of labels: g (x) g
    cnt = collections.Counter(); cnt_pp = collections.Counter()
    for k1 in range(60):
        for k2 in range(60):
            m = int(mk[k1] * mk[k2])
            if not m: continue
            cnt[sgn_k(k1 + k2)] += m
            s1, s2 = sgn_k(k1), sgn_k(k2)
            kind = "undef_one" if (s1 == 0 or s2 == 0) else ("++" if s1 == 1 and s2 == 1 else ("--" if s1 == -1 and s2 == -1 else "+-"))
            ssum = sgn_k(k1 + k2)
            cnt_pp[(kind, ssum)] += m
    say("   g (x) g (61504 dims): total-frequency sign counts (sign sin(2 pi (k1+k2)/60)) (+1, -1, 0):", {k: int(v) for k, v in cnt.items()})
    say("   by (sign of each, sign of total):", {f"{a}->{b}": int(v) for (a, b), v in sorted(cnt_pp.items())})
    npp = sum(int(mk[k1] * mk[k2]) for k1 in range(1, 30) for k2 in range(1, 30)); npp_lt = sum(int(mk[k1] * mk[k2]) for k1 in range(1, 30) for k2 in range(1, 30) if k1 + k2 < 30)
    say(f"   ++ sector (0<k1,k2<30): {npp} dims, of which k1+k2<30 (J_tot = J (x) 1): {npp_lt}; k1+k2>30 (aliased, J_tot = -J (x) 1): {sum(int(mk[k1]*mk[k2]) for k1 in range(1,30) for k2 in range(1,30) if k1+k2>30)}; k1+k2 = 30 (undefined): {sum(int(mk[k1]*mk[k2]) for k1 in range(1,30) for k2 in range(1,30) if k1+k2==30)}")
    # symmetric / antisymmetric squares via characters
    chi = np.array([int(np.trace(P[t % 60])) for t in range(121)], dtype=float)
    def spec2(sign):
        out = np.zeros(60)
        for k in range(60):
            out[k] = sum(np.exp(-2j * np.pi * k * t / 60) * ((chi[t] ** 2 + sign * chi[2 * t]) / 2) for t in range(60)).real / 60
        return np.rint(out).astype(int)
    sym2 = spec2(+1); alt2 = spec2(-1)
    assert sym2.sum() == 248 * 249 // 2 and alt2.sum() == 248 * 247 // 2
    for nm, sp_ in (("Sym^2 (1 + 3875 + 27000)", sym2), ("Lambda^2 (248 + 30380)", alt2)):
        c = collections.Counter()
        for k in range(60): c[sgn_k(k)] += int(sp_[k])
        say(f"   {nm}: total-frequency sign counts (+1,-1,0):", {k: int(v) for k, v in c.items()}, "; dim", int(sp_.sum()))
        R4[nm] = {k: int(v) for k, v in c.items()}
    # grading by the tick: [g_k1, g_k2] in g_{k1+k2}, and the positive-frequency part is not a subalgebra
    Pk = {}
    om = np.exp(-2j * np.pi / 60)
    Pm = [P[t].astype(complex) for t in range(60)]
    for k in range(60):
        if mk[k] == 0: continue
        Pk[k] = sum((om ** (k * t)) * Pm[t] for t in range(60)) / 60
    rng_ = np.random.default_rng(3); vecs = {k: Pk[k] @ (rng_.normal(size=248) + 1j * rng_.normal(size=248)) for k in Pk}
    chk = max(float(np.abs(Pm[1] @ v - np.exp(2j * np.pi * k / 60) * v).max()) for k, v in vecs.items())
    say("   eigenvectors from the projectors: max |W v - e^{2 pi i k/60} v| =", f"{chk:.1e}")
    ks = sorted(Pk); res_closed = 0.0; nz_out = []; nz_in = 0; zero_pairs = 0; tot_pairs = 0
    for k1 in ks:
        A1 = ADm(vecs[k1])
        for k2 in ks:
            y = A1 @ vecs[k2]; tot_pairs += 1; ny = float(np.abs(y).max()); k3 = (k1 + k2) % 60
            if ny < 1e-9: zero_pairs += 1; continue
            assert k3 in Pk, (k1, k2, k3)
            res_closed = max(res_closed, float(np.abs(Pk[k3] @ y - y).max()))
            if 0 < k1 < 30 and 0 < k2 < 30:
                if 0 < k3 < 30: nz_in += 1
                else: nz_out.append((k1, k2, k3))
    say(f"   bracket maps g_k1 x g_k2 into g_(k1+k2): max residual {res_closed:.1e} over {tot_pairs - zero_pairs} nonvanishing (k1,k2) of {tot_pairs} ({zero_pairs} vanish on the random test vectors)")
    say(f"   positive-frequency part g_+ = sum of g_k, 0<k<30: pairs with nonzero bracket staying in g_+: {nz_in}; landing outside g_+ (k1+k2 >= 30): {len(nz_out)}, e.g. {nz_out[:6]}  => g_+ is NOT closed under the bracket")
    R4.update(dict(spectrum={int(k): int(m) for k, m in enumerate(mk) if m}, tot_pairs=tot_pairs, zero_pairs=zero_pairs, bracket_grading_resid=res_closed, nonzero_pp_in=nz_in, nonzero_pp_out=len(nz_out), nz_out_examples=nz_out[:20],
                   sym2=sym2.tolist(), alt2=alt2.tolist(), g_x_g_total_sign={int(k): int(v) for k, v in cnt.items()}))
    RES['part4'] = R4; save()
