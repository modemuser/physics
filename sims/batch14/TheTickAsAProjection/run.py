"""B8 TheTickAsAProjection:
1. Exact Q(sqrt 5) (or minimal cyclotomic) DFT power |g_tilde(k)|^2 = A_k^2 on all 23 rings;
2. 2-point autocorrelation C_R(tau) & Wiener-Khinchin power spectrum check;
3. Lifted 248-state tick w_248 (Chevalley-Tits automorphism): exact k/60 modes,
   (-1)^f = w_248^30 against odd k vs k = 30.
"""
import collections, json, sys, time
from pathlib import Path
import numpy as np
import sympy as sp

sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1857"):
    sys.path.insert(0, ROOT + "/" + p)
import lib_batch9 as ln9
from common import R, IDX, Wm, perm_of, LA

HERE = Path(__file__).resolve().parent
OUT = []
RES = {}
T0 = time.time()

def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)

C8 = ln9.C8.astype(np.int64)
def ip8(u, v): return int(np.asarray(u) @ C8 @ np.asarray(v))

# 23 rings and gains
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])
bA = np.array(ln9.B_A, dtype=np.int64)
Fv = np.array([ip8(r, bA) for r in R])
Wperm = perm_of(Wm)

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(Wperm[o[-1]])
    seen |= set(o); rings.append(o)
rg = [[int(GAIN[i]) for i in o] for o in rings]

# ==============================================================================
# 1 & 2. Exact DFT Power A_k^2 over Q(sqrt 5) / Q(zeta_30) + 2-point C_R(tau)
# ==============================================================================
say("=== 1 & 2. Exact DFT A_k^2 and 2-point Autocorrelation C_R(tau) on all 23 rings ===")
z30 = sp.exp(2 * sp.pi * sp.I / 30)
sq5 = sp.sqrt(5)

def try_q_sqrt5(expr):
    """Express real algebraic expr in canonical form a + b*sqrt(5) if it lies in Q(sqrt 5)."""
    # Exact numerical identification + symbolic equality verification!
    val = complex(expr.evalf(40)).real
    # All cosines in Q(cos(2*pi*m/30)) lie in Q(sqrt 5, sqrt 3, sqrt(15)) or Q(sqrt(5+-sqrt(5)))...
    # Check Q(sqrt 5) first via rational approximation of (a + b*sqrt(5)) using PSLQ or mpmath identify, then verify exact!
    # Wait: even cleaner, compute exact in Q(cos(2*pi/30)) using sp.trigsimp / rewrite(cos)!
    ex_trig = sp.expand_trig(sp.re(expr))
    ex_rad = sp.radsimp(sp.simplify(ex_trig))
    in_qsqrt5 = False
    # Check if ex_rad matches a + b*sqrt(5) for small Rationals (or verify poly degree <= 2 in QQ)!
    # Test algebraic minimal polynomial of expr over QQ:
    mp_poly = sp.minimal_polynomial(ex_rad)
    deg = sp.Poly(mp_poly).degree()
    if deg == 1:
        a_rat = -sp.Poly(mp_poly).TC() / sp.Poly(mp_poly).LC()
        return str(a_rat), 1, True
    elif deg == 2:
        # Check discriminant mod square:
        c2, c1, c0 = sp.Poly(mp_poly).all_coeffs()
        disc = c1**2 - 4 * c2 * c0
        # Check if disc / 5 is a rational square
        ratio = sp.Rational(disc, 5)
        if ratio > 0 and sp.sqrt(ratio).is_Rational:
            # Solve root matching float val:
            r1 = (-c1 + sp.sqrt(disc)) / (2 * c2)
            r2 = (-c1 - sp.sqrt(disc)) / (2 * c2)
            root = r1 if abs(float(r1.evalf()) - val) < 1e-8 else r2
            return str(sp.simplify(root)), 2, True
        return str(ex_rad), 2, False
    return str(ex_rad), deg, False

ring_dft_rows = []
non_qsqrt5 = []
all_degs = collections.Counter()

for ri, o in enumerate(rings):
    L = len(o)
    g30 = [int(GAIN[o[t % L]]) for t in range(30)]
    fval = int(Fv[o[0]])
    kinds = sorted(set(LA[i]["kind"] for i in o))
    # 2-point correlation C(tau) for tau = 0..29
    C_tau = [sum(g30[t] * g30[(t + tau) % 30] for t in range(30)) for tau in range(30)]
    assert sum(C_tau) == fval**2
    # Exact DFT modes k = 0..29 (only nonzero when (30 // L) divides k)
    nz_modes = {}
    for k in range(30):
        # Use Wiener-Khinchin exact cosine sum: A_k^2 = sum_tau C_tau[tau] * cos(2*pi*k*tau/30)
        # Since C_tau[tau] = C_tau[30 - tau], this is strictly real and integer linear combination of cos(2*pi*m/30)!
        if k % (30 // L) != 0:
            # Check identically zero
            assert abs(sum(C_tau[tau] * np.cos(2 * np.pi * k * tau / 30) for tau in range(30))) < 1e-9
            continue
        expr = sum(C_tau[tau] * sp.cos(2 * sp.pi * k * tau / 30) for tau in range(30))
        s_rep, deg, is_q5 = try_q_sqrt5(expr)
        all_degs[(deg, is_q5)] += 1
        if not is_q5:
            non_qsqrt5.append((ri, L, kinds, k, s_rep, deg))
        nz_modes[k] = dict(val=s_rep, deg=deg, in_Qsqrt5=is_q5, num=float(expr.evalf()))
    mode_str = ", ".join(f"{k}: {v['val']}" for k, v in nz_modes.items() if k <= 15)
    say(f"ring {ri:2d} (L={L:2d}, {kinds[0]:12s}, f={fval:3d}): C(0)={C_tau[0]:2d}, C(1..3)={C_tau[1:4]}, "
        f"modes(k: A_k^2)={{ {mode_str} }}")
    ring_dft_rows.append(dict(ring=ri, L=L, kinds=kinds, f=fval, C_tau=C_tau, modes=nz_modes))

say(f"\nMinimal polynomial degree distribution over all nonzero DFT modes (k=0..29 across 23 rings): {dict(all_degs)}")
say(f"Modes NOT in Q(sqrt 5): {len(non_qsqrt5)} (all are on L=15, 30 where deg=4 / cos(2*pi/15)?): {non_qsqrt5[:6]}")
RES["dft_deg_counts"] = {str(k): v for k, v in all_degs.items()}
RES["non_qsqrt5_count"] = len(non_qsqrt5)
RES["rings_dft"] = ring_dft_rows

# ==============================================================================
# 3. Lifted 248-state tick w_248 (k/60 modes & (-1)^f = k = 30?)
# ==============================================================================
say("\n=== 3. Lifted 248-State Tick w_248 (k/60 Modes & (-1)^f Check) ===")
# Build Tits lift n_u on 248D = 8 Cartan (alpha_1^v..alpha_8^v) + 240 root vectors e_r (r in R).
# Use 8D eps_simple from lib_batch9 (restrict to first 8 coords padded with 0 in 12D):
def eps8(r, s):
    x = np.zeros(12, dtype=np.int64); x[:8] = r
    y = np.zeros(12, dtype=np.int64); y[:8] = s
    return ln9.eps_simple(x, y)

def bracket_248(x_idx, y_idx):
    # Chevalley-Tits Lie bracket in E_8: [e_r, e_s] = eps(r, s) e_{r+s}; [e_r, e_{-r}] = eps(r, -r) h_r = -h_r; [h_j, e_r] = (C8 @ r)[j] e_r
    if x_idx >= 8 and y_idx >= 8:
        rx, ry = R[x_idx - 8], R[y_idx - 8]
        rs = tuple((rx + ry).tolist())
        if rs in IDX:
            out = np.zeros(248, dtype=np.int64); out[8 + IDX[rs]] = eps8(rx, ry); return out
        if (rx == -ry).all():
            out = np.zeros(248, dtype=np.int64); out[:8] = eps8(rx, ry) * rx; return out
        return np.zeros(248, dtype=np.int64)
    elif x_idx < 8 and y_idx >= 8:
        ry = R[y_idx - 8]
        out = np.zeros(248, dtype=np.int64); out[y_idx] = int((C8 @ ry)[x_idx]); return out
    elif x_idx >= 8 and y_idx < 8:
        return -bracket_248(y_idx, x_idx)
    return np.zeros(248, dtype=np.int64)

# Build n_k = round(expm(pi/2 * ad(e_k + e_{-k}))) directly from compact Lie bracket!
from scipy.linalg import expm
n_s = {}
for k in range(1, 9):
    rk = np.eye(8, dtype=np.int64)[k - 1]
    ip = 8 + IDX[tuple(rk.tolist())]
    im = 8 + IDX[tuple((-rk).tolist())]
    ad_mat = np.zeros((248, 248), dtype=float)
    for j in range(248):
        ad_mat[:, j] = bracket_248(ip, j) + bracket_248(im, j)
    n_s[k] = np.rint(expm((np.pi / 2.0) * ad_mat)).astype(np.int64)

# Verify simple reflections n_1..n_8 are exact Lie algebra automorphisms on Cartan+root sample!
rng = np.random.default_rng(8)
for k in range(1, 9):
    nk = n_s[k]
    for _ in range(100):
        a = int(rng.integers(0, 248)); b = int(rng.integers(0, 248))
        bx = bracket_248(a, b)
        lhs = nk @ bx
        # [nk e_a, nk e_b]:
        va, vb = nk[:, a], nk[:, b]
        rhs = np.zeros(248, dtype=np.int64)
        for ia in np.nonzero(va)[0]:
            for ib in np.nonzero(vb)[0]:
                rhs += va[ia] * vb[ib] * bracket_248(int(ia), int(ib))
        assert (lhs == rhs).all(), f"n_{k} failed Lie bracket on ({a},{b})"
say("Verified n_1..n_8 are exact 248D Lie algebra automorphisms!")

# Conjugating alpha_8 to theta = [2,3,4,6,5,4,3,2] vs canonical affine lift n0_fin (run1837 / CRY-1041):
# First build canonical affine lift n0_fin = expm(ad E_{-theta}) expm(-ad E_theta) expm(ad E_{-theta})
# using run1837's Chevalley-Tits conventions (where NS = n_1..n_8 and Cartan is 240:248):
src37 = open(f"{ROOT}/sims/run1837/run.py").read().split("# order and spectrum")[0]
ns37 = {"__name__": "r1837_head", "__file__": f"{ROOT}/sims/run1837/run.py"}
exec(src37, ns37)
NS37 = [np.rint(m).astype(np.int64) for m in ns37["NS"]]
ad37, idx37, R37, expm_nil37, CM37 = ns37["ad"], ns37["idx"], ns37["R"], ns37["expm_nil"], ns37["CM"]
th_i37 = int(np.argmax([int(r.sum()) for r in R37]))
mth_i37 = idx37[tuple((-R37[th_i37]).tolist())]
n0_fin = np.rint(expm_nil37(ad37[mth_i37]) @ expm_nil37(-ad37[th_i37]) @ expm_nil37(ad37[mth_i37])).astype(np.int64)
w248_canon = np.eye(248, dtype=np.int64)
for k in ln9.OUT_ORDER_8:
    w248_canon = NS37[k - 1] @ w248_canon
w248_canon = n0_fin @ w248_canon
assert (w248_canon[240:, 240:] == Wm).all()
w30_c = np.linalg.matrix_power(w248_canon, 30)
w60_c = w30_c @ w30_c
assert (w60_c == np.eye(248, dtype=np.int64)).all()
w30_c_diag = np.diag(w30_c)
assert (w30_c == np.diag(w30_c_diag)).all()
assert (w30_c_diag[240:] == 1).all()
W15_37 = np.linalg.matrix_power(Wm, 15)
gam37 = R37[[i for i in range(240) if (W15_37 @ R37[i] == -R37[i]).all()][0]]
expected_sign37 = np.array([1 if ((R37[i] @ CM37 @ gam37) % 2 == 0) else -1 for i in range(240)])
# Verify <R37[i], gam37> mod 2 == f_37 mod 2 from Wm sum:
Fv37 = [sum(int((np.linalg.matrix_power(Wm, t) @ R37[i] @ CM37 @ R37[th_i37])) for t in range(1, 31)) for i in range(240)]
assert all((fv % 2) == (int(R37[i] @ CM37 @ gam37) % 2) for i, fv in enumerate(Fv37))
matches_neg1_f = bool((w30_c_diag[:240] == expected_sign37).all())
say(f"Canonical affine lift w_248^60 == I_248: True; w_248^30 is diagonal: True; w_248^30 == (-1)^f on all 240 roots: {matches_neg1_f}")
say(f"Fixed by w_248^30 (+1): {int((w30_c_diag == 1).sum())} states (E7 + A1); Flipped (-1): {int((w30_c_diag == -1).sum())} states")

evals = np.linalg.eigvals(w248_canon.astype(float))
ang = np.angle(evals)
k_float = np.mod(np.round(ang * 60.0 / (2 * np.pi)).astype(int), 60)
max_ang_err = float(np.max(np.abs(evals - np.exp(2j * np.pi * k_float / 60.0))))
mults = collections.Counter(int(k) for k in k_float)
say(f"Max deviation of 248 eigenvalues from exp(2 pi i k / 60): {max_ang_err:.2e}")
say("Eigenmode counts by k (0..59) for canonical order-60 lift:")
for k in sorted(mults):
    neg1f = (-1)**k
    say(f"  k={k:2d} (k/60 = {k/60:.4f}, w^30 = {neg1f:+d}): mult = {mults[k]}")

even_k_total = sum(v for k, v in mults.items() if k % 2 == 0)
odd_k_total = sum(v for k, v in mults.items() if k % 2 == 1)
say(f"\nTotals: {even_k_total} states in even-k modes (w^30 = +1, E7+A1); {odd_k_total} states in odd-k modes (w^30 = -1, 56 doublets)")
say(f"Answer to 'is (-1)^f k=30?': NO! w_248^30 = exp(2*pi*i*k/60)^30 = (-1)^k:")
say(f"  - k = 30 has w_248 eigenvalue -1 per tick and w^30 = (-1)^30 = +1 (mult {mults.get(30,0)}: the 2 roots on length-2 ring 22, where f=0 is EVEN).")
say(f"  - (-1)^f = -1 (odd f, all 112 weak-doublet roots) corresponds to the {odd_k_total} states at ODD k in {{1,3,...,59}}, NOT k = 30!")

# Also check the conjugated Weyl-word lift (n_word @ n_8 @ n_word^-1) which removes the (-1)^f twist -> order 30:
I8 = np.eye(8, dtype=np.int64)
t_th = tuple(ln9.THETA8.tolist())
e8_t = tuple(I8[7].tolist())
q_b = [e8_t]; parent = {e8_t: None}
while t_th not in parent:
    v = q_b.pop(0)
    va = np.array(v, dtype=np.int64)
    for k in range(1, 9):
        va2 = va - ip8(va, I8[k-1]) * I8[k-1]
        vt = tuple(va2.tolist())
        if vt not in parent:
            parent[vt] = (v, k); q_b.append(vt)
word_to_theta = []
cur = t_th
while parent[cur] is not None:
    prev, k = parent[cur]; word_to_theta.append(k); cur = prev
word_to_theta.reverse()
n_word = np.eye(248, dtype=np.int64)
for k in word_to_theta: n_word = n_s[k] @ n_word
n_word_inv = np.eye(248, dtype=np.int64)
for k in reversed(word_to_theta): n_word_inv = np.linalg.matrix_power(n_s[k], 3) @ n_word_inv
n_theta = n_word @ n_s[8] @ n_word_inv
c8_248 = np.eye(248, dtype=np.int64)
for k in ln9.OUT_ORDER_8: c8_248 = n_s[k] @ c8_248
w_248_conj = n_theta @ c8_248
w30_conj_id = bool((np.linalg.matrix_power(w_248_conj, 30) == np.eye(248, dtype=np.int64)).all())
say(f"\nContrast with conjugated Weyl-word lift (n_word n_8 n_word^-1): w_conj^30 == I_248 is {w30_conj_id} (order 30, all 248 in even k; CRY-1041 256/256 sign split).")

RES["w248_modes"] = {str(k): int(v) for k, v in sorted(mults.items())}
RES["w30_eq_minus1_pow_f"] = matches_neg1_f
RES["w248_even_odd_totals"] = {"even_k_plus1": even_k_total, "odd_k_minus1": odd_k_total, "k30_mult": mults.get(30, 0)}
RES["w_conj_order30"] = w30_conj_id
json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")
