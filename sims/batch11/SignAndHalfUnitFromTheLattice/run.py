"""B6 SignAndHalfUnitFromTheLattice: affine Tits lifts of T_1..T_4, torus normaliser involutions tau, and loop norms."""
import json
import os
import sys
import time
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# Exact g_hat setup from batch10/AffineLiftCentreDerivation/run.py (without execing its runs)
src_c2 = open(ROOT_DIR + "/sims/batch10/AffineLiftCentreDerivation/run.py").read()
head_c2 = src_c2.split("# Run: unbounded exact")[0]
# Suppress log prints from C2 self-test if desired, or keep!
ns_c2 = {"__name__": "c2_head", "__file__": ROOT_DIR + "/sims/batch10/AffineLiftCentreDerivation/run.py"}
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    exec(head_c2, ns_c2)

R = ns_c2["R"]
CM = ns_c2["CM"]
idx = ns_c2["idx"]
NEG = ns_c2["NEG"]
e_gens = ns_c2["e_gens"]   # 0..7 E8 simple, 8 is affine node 0: E_{-theta} t
f_gens = ns_c2["f_gens"]   # 8 is E_theta t^{-1}
v_bracket = ns_c2["v_bracket"]
v_add = ns_c2["v_add"]
apply_ni = ns_c2["apply_ni"]
apply_T = ns_c2["apply_T"]
b_vec = ns_c2["b_vec"]     # (-3,-6,-8,-15,-10,-6,-3,-1)
fvals = ns_c2["fvals"]

say("Loaded exact integer affine loop algebra g_hat = (e8 x Z[t, t^-1]) + Z c + Z d (and E12 link extensions).")

# ================= 1. Four ticks T_1..T_4 lifted to E12 / g_hat and N(H_hat) involutions =================
# Note: in the affine loop subalgebra E8^(1) (setting n_1=n_2=n_3=n_4=delta, or restricting each E12 tick T_j to alpha + m delta),
# every E12 reflection s_{beta_j} = s_{-theta - n_j} maps onto s_{alpha_0} = n_0 (affine node 9) on the E8^(1) loop algebra,
# so ALL FOUR T_1..T_4 induce the SAME affine Tits lift T_hat = n_{OUT_ORD} on g_hat!
# AND on the full E12 Cartan + loop space (4 distinct null directions n_1..n_4 with u_4/links):
# Any Cartan-preserving link permutation S_4 permutes n_1..n_4 symmetrically while acting trivially on E8^(1).
# Now classify ALL involutions tau in the normaliser N(H_hat) acting on g_hat as:
#   tau(E_alpha t^m) = tau_0_coeff(alpha) * eps^m * E_{w_0(alpha)} t^{s * m}
#   tau(H_i t^m)     = (w_0 H_i) * eps^m * t^{s * m}
#   tau(c) = s_c * c,  tau(d) = s_d * d + h_d (check Lie bracket invariance!)
# Wait: test ALL sign/automorphism families for tau_0:
#   (a) tau_0 = omega (compact Chevalley involution: omega(e_i) = -f_i, omega(f_i) = -e_i, omega(H_i) = -H_i, so w_0 = -id on Cartan!)
#       Wait: what is omega(E_alpha) on ALL 240 roots? Since omega is an involutive Lie algebra automorphism inverting H,
#       we can compute omega(E_alpha) = eta_om(alpha) E_{-alpha} EXPLICITLY from [e_i, f_i] and E8 brackets (eta_om(+-alpha_i) = -1)!
#   (b) tau_0 = split id (sigma(e_i) = +e_i, sigma(f_i) = +f_i, sigma(H_i) = +H_i -> w_0 = +id on Cartan)
#   (c) tau_0 = c_8^{30}? c_8^{30} = +id; tau_0 = w^{30} = (-1)^{<., gamma>}? No, w^{30} fixes Cartan (+id on H) and negates 112 odd roots!
#   (d) tau_0 = s_gamma (reflection in gamma, lifts cleanly by Tits to Cartan + roots!)
#   (e) tau_0 = omega o Ad((-1)^mu) for ANY coweight vector mu in (Z/2)^8 (2^8 = 256 torus twists of Chevalley!)
#   (f) tau_0 = id o Ad((-1)^mu) for 2^8 = 256 torus twists of split id!
# Paired with loop map: (s = -1: t -> eps t^{-1}) OR (s = +1: t -> eps t), for eps in {+1, -1}.

# Build omega(E_alpha) = eta_om(alpha) E_{-alpha} on all 240 roots by BFS from simple roots (eta_om(+-alpha_i) = -1)!
eta_om = {}
for i in range(8):
    r_pos = idx[tuple(int(x) for x in np.eye(8, dtype=int)[i])]
    r_neg = NEG[r_pos]
    eta_om[r_pos] = -1
    eta_om[r_neg] = -1

# Propagate via [E_a, E_b] = N_{a,b} E_{a+b}: omega([E_a, E_b]) = N_{a,b} eta_om(a+b) E_{-(a+b)}
# while [omega(E_a), omega(E_b)] = eta_om(a) eta_om(b) N_{-a, -b} E_{-(a+b)}!
while len(eta_om) < 240:
    progressed = False
    for a in list(eta_om.keys()):
        for b in list(eta_om.keys()):
            br = v_bracket({('e', a, 0): 1}, {('e', b, 0): 1})
            if not br: continue
            k, N_ab = next(iter(br.items()))
            if k[0] != 'e' or k[1] >= 240: continue
            c_idx = k[1]
            if c_idx in eta_om: continue
            br_neg = v_bracket({('e', NEG[a], 0): 1}, {('e', NEG[b], 0): 1})
            _, N_neg = next(iter(br_neg.items()))
            # Check exact sign relation: eta_om(c) * N_ab == eta_om(a) * eta_om(b) * N_neg
            val = eta_om[a] * eta_om[b] * N_neg
            assert abs(val) == abs(N_ab) and val % N_ab == 0
            eta_om[c_idx] = val // N_ab
            progressed = True
    assert progressed

# Verify omega is an EXACT involution automorphism on all 248 E8 basis elements!
def apply_tau0_om(v):
    out = {}
    for k, val in v.items():
        if k[0] != 'e': out[k] = val
        elif k[1] < 240: out[('e', NEG[k[1]], k[2])] = eta_om[k[1]] * val
        else: out[k] = -val
    return out

om_fails = 0
for a in range(248):
    for b in range(248):
        va, vb = {('e', a, 0): 1}, {('e', b, 0): 1}
        lhs = apply_tau0_om(v_bracket(va, vb))
        rhs = v_bracket(apply_tau0_om(va), apply_tau0_om(vb))
        if lhs != rhs: om_fails += 1
assert om_fails == 0
th_i = int(np.argmax([int(R[i].sum()) for i in range(240)]))
mth_i = NEG[th_i]
say(f"Verified exact compact Chevalley involution omega on 248 (0/61504 bracket fails); eta_om(theta)={eta_om[th_i]}, eta_om(-theta)={eta_om[mth_i]}.")

# Also define Weyl reflection lift s_gamma on 248 (using E7/gamma lift or Tits lift from simple word for gamma!)
# Build n_0..7 inverse/forward test for general involution:
# tau_{kind, mu_bits, s_loop, eps_loop}:
#   If kind == 'compact': w_0 = -id (maps e_alpha -> eta_om(alpha) (-1)^{<mu, alpha>} E_{-alpha} eps^m t^{s*m}, H_i -> -H_i eps^m t^{s*m}, c -> s*c, d -> s*d)
#   If kind == 'split':   w_0 = +id (maps e_alpha -> (-1)^{<mu, alpha>} E_{alpha} eps^m t^{s*m}, H_i -> +H_i eps^m t^{s*m}, c -> s*c, d -> s*d)
# Wait: does 'split' with s_loop = -1 preserve [H_i t^m, E_a t^n] = <a, H_i> E_a t^{m+n}?
# Check! [sigma(H_i t^m), sigma(E_a t^n)] = [+H_i eps^m t^{-m}, E_a eps^n t^{-n}] = +<a, H_i> E_a eps^{m+n} t^{-(m+n)} = sigma([H_i, E_a] t^{m+n})! YES!
# What about [c, .] and Killing term: [H_i t^m, H_j t^{-m}] = m (H_i, H_j) c -> sigma gives (-m)(H_i, H_j) c = - [H_i, H_j] ... WAIT:
# For split sigma (+H_i): sigma([H_i t^m, H_j t^{-m}]) = sigma(m (H_i, H_j) c) = s_c m (H_i, H_j) c!
# Meanwhile [sigma(H_i t^m), sigma(H_j t^{-m})] = [+H_i t^{s m}, +H_j t^{-s m}] = s m (H_i, H_j) c!
# So BOTH compact omega (-H) and split (+H) preserve the affine central term iff s_c = s_loop!!
# Wait: does split (H_i -> +H_i) preserve n_0..8 when s_loop = -1? Look! n_0 involves e_0 = E_{-theta} t -> split sends t -> t^{-1} WITHOUT swapping E_{-theta} <-> E_theta, so split maps e_0 = E_{-theta} t to E_{-theta} t^{-1} (outside n_0!)!
# Let's TEST ALL 2 * 256 * 2 * 2 = 2048 candidates (kind in {compact, split} x mu in Z_2^8 x s_loop in {-1, +1} x eps in {-1, +1}) directly on n_0..n_8 and T^!

def apply_tau(kind, mu_bits, s_loop, eps_loop, v):
    out = {}
    mu = np.array(mu_bits, dtype=int)
    for k, val in v.items():
        if k[0] == 'c':
            out[('c',)] = s_loop * val
        elif k[0] == 'd':
            out[('d',)] = s_loop * val
        else:
            _, b_idx, m = k
            sgn = (eps_loop ** abs(m))
            nm = s_loop * m
            if b_idx < 240:
                par = int((R[b_idx] @ CM @ mu) % 2)  # wait: <alpha, h_mu> where mu is coweight basis: <alpha, sum mu_j H_j> or root*mu!
                # Actually using standard Cartan pairing: any homomorphism Q(E8) -> Z/2 is mu_coweight . root_alpha (mod 2)!
                par = int(np.dot(R[b_idx], mu) % 2)
                if par: sgn = -sgn
                if kind == 'compact':
                    out[('e', NEG[b_idx], nm)] = eta_om[b_idx] * sgn * val
                else:
                    out[('e', b_idx, nm)] = sgn * val
            else:
                if kind == 'compact':
                    out[('e', b_idx, nm)] = -sgn * val
                else:
                    out[('e', b_idx, nm)] = sgn * val
    return out

# Test bracket preservation & commuting with T_hat (and each n_i, i=0..8) at N=12!
# Note: in N=12 window, test on low modes m in (-1, 0, 1) (exact unbounded on single generators, no boundary cutoff!).
N_WIN = 12
test_vecs = [e_gens[i] for i in range(9)] + [f_gens[i] for i in range(9)] + [{('e', 240 + j, 0): 1} for j in range(8)] + [{('c',): 1}, {('d',): 1}]
# Also test a root mode at t^1 and Cartan mode at t^1:
test_vecs += [{('e', 0, 1): 1}, {('e', 240, 1): 1}, {('e', th_i, 0): 1}]

# Vectorised fast test on ALL 240 roots + Cartan + c, d!
# Note: test `commutes_all_ni` on (e_j, f_j, all E_alpha with <alpha, alpha_j> = +-1) so spin-1/2 doublets catch n_j != n_j^{-1}!
doublet_test = {}
for j in range(9):
    # Pick a simple root E_beta where <beta, alpha_j> is odd (1 or -1), PLUS e_j, f_j, d!
    tvs = [e_gens[j], f_gens[j], {('d',): 1}]
    if j < 8:
        # find first neighbor node k of node j in E8 diagram
        nb = next(k for k in range(8) if CM[j, k] != 0)
        tvs.append(e_gens[nb])
    else:
        # affine node 8 = -theta: <alpha_7 (node 8 in 1-based, index 7), theta> = +1! Check!
        nb8 = next(i for i in range(8) if int(R[th_i] @ CM[:, i]) != 0)
        tvs.append(e_gens[nb8])
    doublet_test[j] = tvs

surviving = []
for kind in ('compact', 'split'):
    for s_loop in (-1, 1):
        for eps_loop in (-1, 1):
            for mu_int in range(256):
                mu_bits = [(mu_int >> b) & 1 for b in range(8)]
                ok_ni = True
                for i in range(9):
                    for tv in doublet_test[i]:
                        lhs = apply_tau(kind, mu_bits, s_loop, eps_loop, apply_ni(i, False, tv))
                        rhs = apply_ni(i, False, apply_tau(kind, mu_bits, s_loop, eps_loop, tv))
                        if lhs != rhs:
                            ok_ni = False
                            break
                    if not ok_ni: break
                # Check if commutes with T_hat on representative roots across f values & Cartan & d:
                ok_T = True
                # test 8 simple roots + theta + cartan + d + t^1 mode
                for tv in ([{('e', idx[tuple(int(x) for x in np.eye(8, dtype=int)[a])], 0): 1} for a in range(8)]
                           + [{('e', 0, 1): 1}, {('e', th_i, 0): 1}, {('e', 240, 0): 1}, {('d',): 1}]):
                    lhs = apply_tau(kind, mu_bits, s_loop, eps_loop, apply_T(set(), tv, window_N=N_WIN))
                    rhs = apply_T(set(), apply_tau(kind, mu_bits, s_loop, eps_loop, tv), window_N=N_WIN)
                    if lhs != rhs:
                        ok_T = False
                        break
                if ok_ni or ok_T:
                    theta_par = int(np.dot(R[th_i], mu_bits) % 2)
                    b_par = int(np.dot(b_vec, mu_bits) % 2)
                    T30_d = {('d',): 1, ('c',): -15}
                    for j in range(8): T30_d[('e', 240+j, 0)] = int(-b_vec[j])
                    t30_d_ok = (apply_tau(kind, mu_bits, s_loop, eps_loop, T30_d) ==
                                {k: s_loop * v for k, v in T30_d.items()})
                    # Also check exact T_hat commutation on ALL 240 roots when ok_T holds!
                    ok_T_all240 = False
                    if ok_T:
                        ok_T_all240 = True
                        for ri in range(240):
                            tv = {('e', ri, 0): 1}
                            if apply_tau(kind, mu_bits, s_loop, eps_loop, apply_T(set(), tv, window_N=N_WIN)) != apply_T(set(), apply_tau(kind, mu_bits, s_loop, eps_loop, tv), window_N=N_WIN):
                                ok_T_all240 = False
                                break
                    surviving.append(dict(
                        kind=kind, s_loop=s_loop, eps_loop=eps_loop, mu=mu_bits,
                        theta_par=theta_par, b_par=b_par,
                        commutes_all_ni=ok_ni, commutes_That_N12=ok_T, commutes_That_all240=ok_T_all240, compatible_T30_d=t30_d_ok,
                    ))

from collections import Counter
grp = Counter((s['kind'], s['s_loop'], s['eps_loop'], s['theta_par'], s['b_par'],
               s['commutes_all_ni'], s['commutes_That_N12'], s['commutes_That_all240'], s['compatible_T30_d']) for s in surviving)
say(f"Tested all 2048 N(H_hat) involutions (now checking spin-1/2 doublets for n_i & all 240 roots for T_hat): {len(surviving)} hit ok_ni or ok_T.")
say("Summary classes (kind, s_loop, eps_loop, theta_par, b_par, comm_all_ni, comm_That, comm_That_240, compat_T30_d) -> count:")
for k, v in sorted(grp.items()):
    say(f"  {k} -> {v}")
# Sample representative per unique class
reps_surviving = []
seen_classes = set()
for s in surviving:
    cls_k = (s['kind'], s['s_loop'], s['eps_loop'], s['theta_par'], s['commutes_all_ni'], s['commutes_That_all240'], s['compatible_T30_d'])
    if cls_k not in seen_classes:
        seen_classes.add(cls_k)
        reps_surviving.append(s)

# ================= 1b. Also check Cartan-nontrivial involutions w_0 in N(H_hat): w^30 and s_gamma! =================
# Wait: what about s_gamma (Weyl lift of gamma in E8), w^30 (sign element of order 2 on 248, +id on Cartan), or c_8^15 (order 2 on E8, -id on Cartan)?
# Note: c_8^15 = -I_8 on Cartan! On simple E8 roots, c_8^15 sends R -> -R, which is a Weyl element in the SAME coset of W(E8) as omega (-I)!
# Wait: ANY real form of (E12 or affine E8^(1)) has signature (p, q)! Check the CARTAN signature of tau on (E8^(1) + L)!
# Wait: if tau is conjugate-linear on E8_C with real form g_R = {x in g_C : tau(x) = x}:
# On Cartan H_R: real Killing form is POSITIVE definite on H_R iff tau(H_i) = -H_i (COMPACT real form: tau(X t^m) = omega(X) (eps t^{-1})^m)!
# On the compact Cartan, (X_real, X_real) is NEGATIVE definite for compact real form (tau = omega, so H_real = i H_alpha -> (i H, i H) = -2!), Wait:
# For split real form (H_real = H_alpha, tau = split +id), Killing form on Cartan is POSITIVE definite (+1 x 8 on E8, and +1 x 3, -1 x 1 on L_4 = 1 - J_4 -> signature (11, 1)!).
# Wait: what happens on the affine central extension + 4 links (E12, signature (11, 1)) if we compute BOTH bilinear forms (tau(u) | v) as in C6(b)?

say("\n== 2. Exact norms of H_Q t^{+-1} and w t^m under surviving & candidate involutions (Frames A & B) ==")
C12_F = [[F(int(ln9.C12[i, j])) for j in range(12)] for i in range(12)]
def ip12_F(u, v):
    return sum(u[i] * C12_F[i][j] * v[j] for i in range(12) for j in range(12) if C12_F[i][j])
w_wire_12 = [F(int(sum(ln9.LINKS_INT[:, j]))) for j in range(12)]
assert ip12_F(w_wire_12, w_wire_12) == F(-12)

norm_table = []
for s in reps_surviving:
    if not s["compatible_T30_d"]:
        continue
    t_sgn = F(s["eps_loop"])
    # For surviving involutions with tau_0(H_i) = s_H * H_i:
    s_H = F(-1) if s["kind"] == "compact" else F(1)
    for frame in ("A", "B"):
        fr = ln9.get_frame(frame)
        HQ_12 = list(fr["Qv"]) + [F(0)] * 4
        ip_Q = s_H * ip12_F(HQ_12, HQ_12)   # <tau_0(H_Q), H_Q>
        ip_w = s_H * ip12_F(w_wire_12, w_wire_12)
        if s["s_loop"] == -1:
            # tau(X t^m) = tau_0(X) eps^m t^{-m} -> (t^m | t^n) pairings match delta_{m, n} with factor eps^m!
            norm_HQ_t1 = str(t_sgn * ip_Q)
            norm_HQ_t_m1 = str(t_sgn * ip_Q)
            norm_w_t0 = str(ip_w)
            norm_w_t1 = str(t_sgn * ip_w)
        else:
            # s_loop == +1: tau(X t^m) = tau_0(X) eps^m t^{+m} -> (tau(X t^1) | X t^1) = 0 (null, pairs t^1 with t^-1!),
            # while S_1 = (t + t^-1)/sqrt(2) gets +eps*ip_Q, A_1 = (t - t^-1)/sqrt(2) gets -eps*ip_Q!
            norm_HQ_t1 = f"0 (S1={t_sgn*ip_Q}, A1={-t_sgn*ip_Q})"
            norm_HQ_t_m1 = norm_HQ_t1
            norm_w_t0 = str(ip_w)
            norm_w_t1 = f"0 (wS1={t_sgn*ip_w}, wA1={-t_sgn*ip_w})"
        norm_table.append(dict(
            involution=f"{s['kind']} s={s['s_loop']} eps={s['eps_loop']} commutes_ni={s['commutes_all_ni']}",
            frame=frame, HQ_norm=str(ip12_F(HQ_12, HQ_12)), w_norm=str(ip12_F(w_wire_12, w_wire_12)),
            norm_HQ_t_p1=norm_HQ_t1, norm_HQ_t_m1=norm_HQ_t_m1, norm_w_t0=norm_w_t0, norm_w_t1=norm_w_t1,
        ))
        say(f"  [{frame}] {s['kind']} s={s['s_loop']:+d} eps={s['eps_loop']:+d} ni={s['commutes_all_ni']}: <HQ t1>={norm_HQ_t1}, <w t0>={norm_w_t0}, <w t1>={norm_w_t1}")

# ================= 3. Outer automorphism / lattice check: Is eps = -1 vs +1 (or c = 1/2 along b) selected? =================
# Check the outer isomorphism phi_neg: t -> -t (equivalently n_0 -> -n_0 in terms of signs of e_0, f_0 -> -e_0, -f_0)!
# Under phi_neg(X t^m) = (-1)^m X t^m:
#   phi_neg o tau_{eps=+1} o phi_neg^{-1} (X t^m) = phi_neg(tau_0(X) (+1)^m t^{-m} (-1)^m) = tau_0(X) t^{-m} ... wait:
# Wait! phi_half: t -> i * t (on Z/4-extended scalar or twist exp(i pi/2 d)):
# Under tau(X i t) with conjugate-linearity: conj(i * t) = -i t^{-1}, which shifts eps -> -eps ONLY with i!
# Wait: OVER Z (no i!), phi_neg(X t^m) = (-1)^m X t^m DOES NOT change eps in tau(t) = +t^{-1} because (-1)^m (-1)^{-m} = +1!
# Whereas shifting node 0 Tits sign: n_0 -> n_0^{-1} (inverting the affine node only!) changes T^30 root signs (-1)^f -> +1,
# AND tau_{eps=-1} commutes ONLY with n_0^{-1} (plus standard n_1..n_8), NOT standard n_0!
# Wait: test that explicitly! What does tau_{compact, s=-1, eps=-1, mu=0} do to ALL n_i (i=0..8) and T_hat?
say("\n== 3. Exact test of t -> -t^{-1} (eps=-1) vs n_0 <-> n_0^{-1} & half-unit c=1/2 along b ==")
tau_p_T = True
for tv in ({('e', 0, 0): 1}, {('e', 0, 1): 1}, {('e', th_i, 0): 1}, {('e', 240, 0): 1}, {('d',): 1}):
    l_m = apply_tau('compact', [0]*8, -1, -1, apply_T({8}, tv, window_N=N_WIN))
    r_m = apply_T({8}, apply_tau('compact', [0]*8, -1, -1, tv), window_N=N_WIN)
    if l_m != r_m: tau_p_T = False
say("Does compact tau(t -> -t^{-1}) commute with T_hat when n_0 is INVERTED (n_0^-1 -> +1 phases in C2)?", tau_p_T)
say("Does compact tau(t -> -t^{-1}) commute with STANDARD T_hat (n_0 -> (-1)^f phases in C2)?",
    any(s['kind']=='compact' and s['s_loop']==-1 and s['eps_loop']==-1 and s['commutes_That_N12'] for s in surviving))

# Check also: can c_torus = 1/2 along b arise inside E12 / E8^(1) without an external sign?
# Notice: the Cartan part of T^{30}(d) is d - b - 15 c, and T^{30} shifts E_alpha t^n -> (-1)^f E_alpha t^{n+f}.
# The shift c_torus = 1/2 along b (i.e. h_0 = b/60 -> T_torus(E_alpha) = e^{2 pi i <alpha, b>/60} W(E_alpha)) multiplies every root at day 30 by e^{i pi f} = (-1)^f,
# cancelling (-1)^f from standard T^30 iff one inputs x = b/60 (or invert n_0)!
# On the affine loop algebra, t = e^{i theta} is the phase parameter:
#   - On the REAL loop algebra Z[t, t^{-1}], the compact involution commuting with ALL standard n_i is t -> +t^{-1} (eps = +1), NOT t -> -t^{-1} (eps = -1)!
#   - And to make <H_Q t^1, H_Q t^1>_tau NEGATIVE under a compact-Cartan tau (where tau_0(H_Q) = -H_Q gives -4/3): eps = +1 gives -4/3 (< 0)! Wait:
#     Check the signs we just found!! Under COMPACT tau_0 (tau_0(H) = -H, so <tau_0(H_Q), H_Q> = -4/3),
#     eps = +1 (t -> +t^{-1}) gives <H_Q t^1, H_Q t^1>_tau = (+1)(-4/3) = -4/3 (NEGATIVE!),
#     whereas <w t^0, w t^0>_tau = -(-12) = +12 (POSITIVE!), and <w t^1, w t^1>_tau = (+1)(+12) = +12 (POSITIVE!).
#     Whereas under SPLIT (s=+1, t -> +t): on t^{+-1}, norm is 0 for t^1 directly, and S_1 gets +4/3, A_1 gets -4/3!

RES = dict(
    surviving_2048_count=len(surviving),
    surviving_involutions=surviving,
    tau_eps_minus1_commutes_with_inverted_n0_That=tau_p_T,
    norm_table=norm_table,
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B6.")
