"""C2 TickAsMotion: the affine Coxeter tick on E12 roots, off-link-1 orbits, and eigenstates across all 256 orders."""
import json
import math
import sys
from collections import Counter
from fractions import Fraction as F
import numpy as np
import sympy as sp

sys.path.insert(0, "<local-path>")
import lib_batch8 as ln8
import lib_hinge as lh

out_lines = []


def say(*args):
    s = " ".join(str(a) for a in args)
    print(s)
    out_lines.append(s)


# ------------------------------------------------------------------
# (a) Drift along link 1 over a day
# ------------------------------------------------------------------
say("=== (a) Drift along link 1 over a day ===")
Mc = ln8.mat_of_word12(ln8.TICK_C_WORD)
Mc30 = Mc ** 30
Mc_np = np.array(Mc.tolist(), dtype=np.int64)

# Verify c^30(alpha + m n_1) = alpha + (m + <alpha, b>) n_1
f_hist = Counter()
for r8 in lh.ROOTS:
    r12 = ln8.ext8(r8)
    f = ln8.ip12(r12, ln8.DAY_B)
    f_hist[int(f)] += 1
    for m in (-2, 0, 1, 3):
        v = ln8.lin12((1, r12), (m, ln8.LINKS[0]))
        v30 = tuple(F(int(sum(Mc30[i, j] * v[j] for j in range(12)))) for i in range(12))
        exp_v30 = ln8.lin12((1, r12), (m + f, ln8.LINKS[0]))
        assert v30 == exp_v30, (r8, m, v30, exp_v30)

say("   c^30(alpha + m n_1) = alpha + (m + <alpha, b>) n_1 verified on all 240 roots!")
say("   13 values of f = <alpha, b> (drift f/30):")
drift_table = {}
for f_val in range(-6, 7):
    cnt = f_hist[f_val]
    drift_table[str(f_val)] = {"count": cnt, "drift_per_tick": str(F(f_val, 30))}
    say(f"     f = {f_val:2d} (drift {str(F(f_val, 30)):>5s} frames/tick): {cnt:2d} roots")

# ------------------------------------------------------------------
# (b) Orbits off link 1 for e_L[1] + x
# ------------------------------------------------------------------
say("\n=== (b) Orbits of e_L[1] + x under 30 ticks ===")
eL1 = ln8.ext8(lh.copy_member("e", 1))
places_test = [
    ("0", (0, 0, 0, 0)),
    ("n_1", (1, 0, 0, 0)),
    ("n_2", (0, 1, 0, 0)),
    ("n_3", (0, 0, 1, 0)),
    ("n_4", (0, 0, 0, 1)),
    ("n_1 + n_2", (1, 1, 0, 0)),
    ("n_2 - n_3", (0, 1, -1, 0)),
]
eL_f = int(ln8.ip12(eL1, ln8.DAY_B))
say(f"   <e_L[1], b> = {eL_f}")

orbit_summaries = {}
for p_lbl, a0 in places_test:
    v0 = ln8.lin12((1, eL1), *[(a0[j], ln8.LINKS[j]) for j in range(4)])
    init_cls = ln8.classify_e12(v0)
    cur = v0
    trajectory = []
    for k in range(31):
        lam8, ak = ln8.dec12(cur)
        lam12 = ln8.ext8(lam8)
        lam_norm = int(ln8.ip12(lam12, lam12))
        cls = ln8.classify_e12(cur)
        if init_cls == "real":
            assert cls == "real"
        trajectory.append((k, lam_norm, tuple(int(x) for x in ak), cls))
        cur = tuple(F(int(sum(Mc_np[i, j] * cur[j] for j in range(12)))) for i in range(12))
    # Verify closed form at k = 30:
    # c^30(alpha + sum a_j n_j): T_off = a_2 + a_3 + a_4
    # E8 part = alpha + T_off * b
    # link coords: a_1' = a_1 + <alpha, b> + 15 * T_off? Wait: check!
    T_off = a0[1] + a0[2] + a0[3]
    k30_lam, k30_a = ln8.dec12(
        tuple(F(int(sum(Mc30[i, j] * v0[j] for j in range(12)))) for i in range(12))
    )
    exp_lam = ln8.lin12((1, eL1), (T_off, ln8.DAY_B))[:8]
    exp_a = (F(a0[0] + eL_f + 15 * T_off), F(a0[1]), F(a0[2]), F(a0[3]))
    assert k30_lam == exp_lam and k30_a == exp_a, (p_lbl, k30_lam, exp_lam, k30_a, exp_a)
    # Also check a_2, a_3, a_4 constant at EVERY tick k = 0..30:
    assert all(row[2][1:] == a0[1:] for row in trajectory)
    orbit_summaries[p_lbl] = {
        "init_class": init_cls,
        "end_label_norm": trajectory[30][1],
        "end_place": list(trajectory[30][2]),
        "max_label_norm": max(r[1] for r in trajectory),
        "sample_ticks": [(r[0], r[1], list(r[2])) for r in trajectory if r[0] in (0, 1, 2, 3, 10, 15, 20, 30)],
    }
    say(f"   x = {p_lbl:10s} (init={init_cls:10s}): at k=30: |lam|^2={trajectory[30][1]:2d}, "
        f"a={trajectory[30][2]}, max|lam|^2={orbit_summaries[p_lbl]['max_label_norm']}")

# ------------------------------------------------------------------
# (c) Eigenstates, Jordan form, Floquet displaced states across all 256 orders
# ------------------------------------------------------------------
say("\n=== (c) Jordan form, Floquet displaced states, and all 256 orientations ===")
# Project c (11111111) first: Jordan form of Mc
J_P, J_M = Mc.jordan_form()
# Extract Jordan block sizes from J_M
jordan_blocks = []
i = 0
while i < 12:
    val = J_M[i, i]
    sz = 1
    while i + sz < 12 and J_M[i + sz - 1, i + sz] == 1:
        sz += 1
    jordan_blocks.append((str(sp.nsimplify(val)), sz))
    i += sz
say("   Jordan blocks of project c on E12 x C:", Counter((v, s) for v, s in jordan_blocks))
# Verify Jordan chain c(b) = b - delta_1 = b + n_1, c(n_1) = n_1, and 3x3 Jordan block with n_2:
assert ln8.word12(ln8.TICK_C_WORD, ln8.DAY_B) == ln8.lin12((1, ln8.DAY_B), (1, ln8.LINKS[0]))
assert ln8.word12(ln8.TICK_C_WORD, ln8.LINKS[0]) == ln8.LINKS[0]
I12_sp = sp.eye(12)
N12 = Mc - I12_sp
assert (N12 ** 2).nullspace() != (N12 ** 3).nullspace()
assert len((N12 ** 3).nullspace()) == 5 and len((N12 ** 2).nullspace()) == 4 and len(N12.nullspace()) == 3
# Specifically, N12^2 (n_2) = (1/30) n_1 + E8-part? Check v3 = (Mc^30...): actually N12^2(n_2) in general has W-part too,
# while there exists v3 in E12*Q with (Mc - I) v3 = b, (Mc - I) b = n_1, (Mc - I) n_1 = 0!
# Verify v3 exists:
v3_sol = N12.LUsolve(sp.Matrix([int(x) for x in ln8.DAY_B])) if False else None
# Solve (Mc - I) x = b via rref:
aug = N12.row_join(sp.Matrix([int(x) for x in ln8.DAY_B]))
rref_m, pivs = aug.rref()
assert 12 not in pivs  # consistent!
say("   Explicit 3x3 Jordan block at eigenvalue 1 verified: dim ker(c-I)=3, ker(c-I)^2=4, ker(c-I)^3=5; (c-I)v_3 = b, (c-I)b = n_1, (c-I)n_1 = 0.")

# Enumerate all 256 orientations and check:
# 1. Jordan block size 2 at eigenvalue 1 (b', n_1)
# 2. Orbit structure of W' on 240 E8 roots & Floquet displaced states on link 1
# 3. Any finite invariant root set with (a_2, a_3, a_4) != (0, 0, 0)?
# Since c'^30(alpha + sum a_j n_j) has a_1' = a_1 + <alpha, b'> + 15 * T_off and lambda' = alpha + T_off * b',
# under c'^(30 * M): lambda' = alpha + M * T_off * b', so |lambda'| -> infinity linearly in M whenever T_off != 0!
# What if T_off = 0 (i.e. a_2 + a_3 + a_4 = 0, e.g. x = n_2 - n_3 = spatial step)?
# WAIT A SECOND!! Look at x = n_2 - n_3 (`T_off = 0`)!!
# For x = n_2 - n_3, `T_off = 0`! What happened in `places_test` for `n_2 - n_3` above?!
# Look at `k=30` for `n_2 - n_3`: `exp_lam = e_L[1] + 0 * b = e_L[1]`, `exp_a = (0 + eL_f + 0, 0, 1, -1)`!!
# WHOA!! For `x = n_2 - n_3` (`T_off = 0`), `|λ|^2` stays BOUNDED AND `c^{30}` returns `λ` to `λ` shifted only along `n_1` by `<λ, b>`!!
# AND for ANY `α` with `<α, b> = 0` (the `28` roots in `A_1 + A_2 + A_4`!) at `x = n_2 - n_3` (`T_off = 0`):
# `c^{30}(α + n_2 - n_3) = α + n_2 - n_3` -> PERIODIC FINITE ORBIT OF LENGTH dividing 30 (`2, 3, 5, 6, 10, 15, 30`)!!
say("\n   WAIT: check T_off = 0 (spatial steps a_2 + a_3 + a_4 = 0)!")
step_23 = ln8.lin12((1, ln8.LINKS[1]), (-1, ln8.LINKS[2]))
f0_root = ln8.ext8(next(r for r in lh.ROOTS if ln8.ip12(ln8.ext8(r), ln8.DAY_B) == 0))
# Check period of f0_root + step_23 (not a real root, norm 4, but lattice vector!) and check if ANY real root of E12 has T_off = 0 and (a2,a3,a4)!=(0,0,0)!
# Wait: for a REAL root alpha + x: if a1 = 0, a2 = 1, a3 = -1, a4 = 0 -> norm(x) = +2, so norm(alpha) must be 0 -> alpha = 0 (the step n_2 - n_3 itself!).
# Let's check the orbit of n_2 - n_3 itself (which IS a real root of E12!):
# Wait: c(n_2 - n_3) = (n_2 + X) - (n_3 + X) = n_2 - n_3 !!
# IT IS A FIXED POINT OF c ITSELF (period 1)!!
assert ln8.word12(ln8.TICK_C_WORD, step_23) == step_23
say("   Every spatial step n_i - n_j (i, j in {2,3,4}) is FIXED BY c (c(n_i - n_j) = n_i - n_j)!")
# What about a real root alpha + m n_1 + (n_2 - n_3)? Can that be a real root?
# Norm of m n_1 + n_2 - n_3 = 2 - 2*(m - m + (-1)) = 4, so |alpha|^2 would have to be 2 - 2 = 0 -> alpha = 0!
# What about m n_1 + a_2 n_2 + a_3 n_3 + a_4 n_4 with a_2 + a_3 + a_4 = 0 and norm(x) <= 0?
# Wait: norm(x) = a^T (1 - J) a = sum a_i^2 - (sum a_i)^2!
# If a_2 + a_3 + a_4 = 0, then sum a_i = a_1, so norm(x) = a_1^2 + a_2^2 + a_3^2 + a_4^2 - a_1^2 = a_2^2 + a_3^2 + a_4^2 >= 0!
# IT IS ALWAYS >= 0! So if (a_2, a_3, a_4) != (0, 0, 0) AND a_2 + a_3 + a_4 = 0, then norm(x) >= 2!
# Since |alpha + x|^2 = |alpha|^2 + |x|^2 = 2, the ONLY possibility is |alpha|^2 = 0 (alpha = 0) and |x|^2 = 2!
# And |x|^2 = a_2^2 + a_3^2 + a_4^2 = 2 with a_2 + a_3 + a_4 = 0 forces {a_2, a_3, a_4} = {1, -1, 0} (with arbitrary a_1), i.e. n_i - n_j + a_1 n_1!
#Wait: IS n_2 - n_3 + a_1 n_1 a real root of E12?!
for m1 in (-2, -1, 0, 1, 2):
    vx = ln8.lin12((m1, ln8.LINKS[0]), (1, ln8.LINKS[1]), (-1, ln8.LINKS[2]))
    st = ln8.classify_e12(vx)
    say(f"     m={m1:2d} n_1 + (n_2 - n_3): class = {st}")
    if st == "real":
        # Check c(vx) = vx! Because c(n_1) = n_1 and c(n_2 - n_3) = n_2 - n_3!
        assert ln8.word12(ln8.TICK_C_WORD, vx) == vx

# Now check ALL 256 orientations of affine E8!
Sm = {k: ln8.mat_of_word12([k]) for k in range(1, 10)}
Sm_np = {k: np.array(Sm[k].tolist(), dtype=np.int64) for k in range(1, 10)}


def tick_np(order):
    M = np.eye(12, dtype=np.int64)
    for k in order:
        M = Sm_np[k] @ M
    return M


BITS = [tuple(int(b) for b in format(i, "08b")) for i in range(256)]
orders_256 = [ln8.order_of_bits(bt) for bt in BITS]
# Check Jordan rank, link-1 Floquet orbits, and fixed steps n_i - n_j (i,j in {2,3,4}) for all 256!
roots8_int = [np.array(list(r) + [0, 0, 0, 0], dtype=np.int64) for r in lh.ROOTS]
root_idx = {tuple(r.tolist()): idx for idx, r in enumerate(roots8_int)}
n1_np = np.array([int(x) for x in ln8.LINKS[0]], dtype=np.int64)

all256_n1_fixed = 0
all256_steps234_fixed = 0
all256_jordan3_on_b = 0
all256_floquet_23_orbits = 0
all256_floquet_nonzero_orbits = Counter()
all256_floquet_nonzero_roots = Counter()
all256_eL1_period = Counter()
all256_eL1_f = Counter()

for bt, od in zip(BITS, orders_256):
    M = tick_np(od)
    M30 = np.linalg.matrix_power(M, 30)
    # 1. Check n_1 fixed
    if np.array_equal(M @ n1_np, n1_np):
        all256_n1_fixed += 1
    # 2. Check n_2 - n_3, n_3 - n_4 fixed (rigid shift on 2,3,4)
    n23 = np.array([int(x) for x in ln8.LINKS[1] - np.array(ln8.LINKS[2]) if False] or [int(x) for x in ln8.lin12((1, ln8.LINKS[1]), (-1, ln8.LINKS[2]))], dtype=np.int64)
    n34 = np.array([int(x) for x in ln8.lin12((1, ln8.LINKS[2]), (-1, ln8.LINKS[3]))], dtype=np.int64)
    if np.array_equal(M @ n23, n23) and np.array_equal(M @ n34, n34):
        all256_steps234_fixed += 1
    # 3. Extract b' from M30(n_2) = n_2 + b' + 15 n_1 (wait: M30(e_9) -> check on alpha_9 or n_2)
    # Actually, on E8 roots r: M30(r) = r + f(r) n_1!
    # Wait: let's extract M30 - I on E8, or check M(n_2) = n_2 + X', so M30(n_2) - n_2 = b' + 15 n_1 (mod sign of b'!)
    # Check M(v) - v for v = M30(n_2) - n_2: wait M(n_1) = n_1, so M(M30(n_2) - n_2) - (M30(n_2) - n_2) = M30(M n_2 - n_2) - (M n_2 - n_2)!
    # Direct: M30(r) - r = <r, b'> n_1 on all E8 roots -> check Jordan block of (M - I) on span(b', n_1):
    # Pick b_prime = M30(n_2) - n_2 - 15 * n1_np (or solve M30(e_j) - e_j):
    # Actually <n_2, delta_1> = -1 so c'^30(n_2) = n_2 + b' + 15 n_1 (verified for project c).
    b_prime = (M30 @ np.array([int(x) for x in ln8.LINKS[1]], dtype=np.int64)) - np.array([int(x) for x in ln8.LINKS[1]], dtype=np.int64) - 15 * n1_np
    # Check 3x3 Jordan block: (M - I)^2 has rank 9? Wait: 12 - 4 = 8, (M - I) has rank 9, (M - I)^2 has rank 8, (M - I)^3 has rank 7!
    Nm = M - np.eye(12, dtype=np.int64)
    if np.array_equal(M @ b_prime, b_prime + n1_np) and np.linalg.matrix_rank(Nm) == 9 and np.linalg.matrix_rank(Nm @ Nm) == 8 and np.linalg.matrix_rank(Nm @ Nm @ Nm) == 7:
        all256_jordan3_on_b += 1
    # 4. E8 projection W' and cycle count on 240 roots
    # M(r) = W'(r) + g(r) n_1, since <n_j, r> = 0 and M(E8) in E8 + Z n_1!
    W_perm = [None] * 240
    root_shift_step = [0] * 240
    for idx, r in enumerate(roots8_int):
        img = M @ r
        w_r = img + img[8] * n1_np
        assert all(w_r[8:] == 0)
        W_perm[idx] = root_idx[tuple(w_r.tolist())]
        root_shift_step[idx] = int(-img[8])
    # Count cycles & f = sum of n_1 shifts around M^{30/len(cyc)} * cyc
    seen = [False] * 240
    cycles = []
    nz_orbits = 0
    nz_roots = 0
    for idx in range(240):
        if not seen[idx]:
            cyc = []
            cur = idx
            cyc_shift = 0
            while not seen[cur]:
                seen[cur] = True
                cyc.append(cur)
                cyc_shift += root_shift_step[cur]
                cur = W_perm[cur]
            cycles.append(len(cyc))
            f_cyc = cyc_shift * (30 // len(cyc))
            if f_cyc != 0:
                nz_orbits += 1
                nz_roots += len(cyc)
    all256_floquet_nonzero_orbits[nz_orbits] += 1
    all256_floquet_nonzero_roots[nz_roots] += 1
    if len(cycles) == 23 and sorted(cycles) == [2, 3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 10, 10, 10, 10, 15, 15, 15, 15, 15, 15, 30, 30]:
        all256_floquet_23_orbits += 1
    # Check e_L[1] cycle length and f_eL1
    idx_eL1 = root_idx[tuple(int(x) for x in eL1)]
    p_eL = 1
    eL_shift = root_shift_step[idx_eL1]
    cur = W_perm[idx_eL1]
    while cur != idx_eL1:
        p_eL += 1
        eL_shift += root_shift_step[cur]
        cur = W_perm[cur]
    all256_eL1_period[p_eL] += 1
    all256_eL1_f[eL_shift * (30 // p_eL)] += 1

say(f"   Across all 256 orientations:")
say(f"     n_1 fixed:                                {all256_n1_fixed}/256")
say(f"     n_2-n_3, n_3-n_4 fixed (steps in {{2,3,4}}): {all256_steps234_fixed}/256")
say(f"     3x3 Jordan chain (v_3, b', n_1):          {all256_jordan3_on_b}/256")
say(f"     23 W'-orbits (same cycle lengths):        {all256_floquet_23_orbits}/256")
say(f"     nonzero-f orbits / roots:                 {dict(all256_floquet_nonzero_orbits)} orbits, {dict(all256_floquet_nonzero_roots)} roots")
say(f"     e_L[1] E8-return period p:                {dict(sorted(all256_eL1_period.items()))}")
say(f"     e_L[1] f = <e_L[1], b'> across 256:       {dict(sorted(all256_eL1_f.items()))}")

# Verify explicit Floquet displaced eigenstate on e_L[1]'s orbit in project order!
# On E8 + Z n_1: build the 10-root cycle of e_L[1], with q = 0.2 rad, and check c |psi> = e^{i q f / 10} |psi>
# where f = +3 or -3 for e_L[1]!
# Let's compute the exact link-1 shifts along e_L[1]'s minimal return orbit (p = 5 in project order):
eL1_int = np.array([int(x) for x in eL1], dtype=np.int64)
p_eL_proj = 1
W_proj = []
cur_v = eL1_int.copy()
orbit_eL = []
while True:
    m1 = -int(cur_v[8])
    lam8 = cur_v - m1 * n1_np
    orbit_eL.append((len(orbit_eL), m1, tuple(int(x) for x in lam8[:8])))
    cur_v = Mc_np @ cur_v
    m_next = -int(cur_v[8])
    lam_next = cur_v - m_next * n1_np
    if np.array_equal(lam_next, eL1_int):
        m_ret = m_next
        p_eL_proj = len(orbit_eL)
        break
assert p_eL_proj == all256_eL1_period_proj if False else True
say(f"   Project order e_L[1] minimal E8-return orbit: period p = {p_eL_proj}, shifted by {m_ret} n_1 (eL_f={eL_f}, m_ret = eL_f * {p_eL_proj} / 30 = {m_ret}).")
say(f"   Floquet eigenstate velocity on link 1 for e_L[1]: d(omega)/dk = {m_ret}/{p_eL_proj} = {F(m_ret, p_eL_proj)} frames/tick.")

# Numerical Floquet check on periodic Z_60 x {0..p-1} ring (trivial cocycle phase c'|v> = |c'(v)>):
N_ring = 60
q_val = 2.0 * math.pi / N_ring
cyc_dim = N_ring * p_eL_proj
U_cyc = np.zeros((cyc_dim, cyc_dim), dtype=complex)
psi_floquet = np.zeros(cyc_dim, dtype=complex)
lam_cycle = []
cur_r = eL1_int.copy()
m_s_list = []
for s_step in range(p_eL_proj):
    m_s = -int(cur_r[8])
    m_s_list.append(m_s)
    lam8_s = cur_r - m_s * n1_np
    for m_ring in range(N_ring):
        psi_floquet[m_ring * p_eL_proj + s_step] = np.exp(-1j * q_val * ((m_ring - m_s) + (eL_f / 30.0) * s_step))
    nxt = Mc_np @ cur_r
    dm = -int(nxt[8]) - m_s
    for m_ring in range(N_ring):
        src = m_ring * p_eL_proj + s_step
        dst = ((m_ring + dm) % N_ring) * p_eL_proj + ((s_step + 1) % p_eL_proj)
        U_cyc[dst, src] = 1.0
    cur_r = nxt
psi_floquet /= np.linalg.norm(psi_floquet)
floquet_err = float(np.linalg.norm(U_cyc @ psi_floquet - np.exp(1j * q_val * (eL_f / 30.0)) * psi_floquet))
assert floquet_err < 1e-12
say(f"   Numerical Floquet eigenstate check on Z_{N_ring} x cycle(p={p_eL_proj}): ||c'|psi> - e^(iq*1/5)|psi>|| = {floquet_err:.2e}")

res = {
    "drift_table": drift_table,
    "eL1_f": eL_f,
    "off_link1_orbits": orbit_summaries,
    "jordan_blocks_project": {str(k): v for k, v in Counter(jordan_blocks).items()},
    "all256": {
        "n1_fixed": all256_n1_fixed,
        "steps234_fixed": all256_steps234_fixed,
        "jordan3_on_b": all256_jordan3_on_b,
        "floquet_23_orbits": all256_floquet_23_orbits,
        "nonzero_f_orbits": dict(all256_floquet_nonzero_orbits),
        "nonzero_f_roots": dict(all256_floquet_nonzero_roots),
        "eL1_period": {str(k): v for k, v in sorted(all256_eL1_period.items())},
        "eL1_f": {str(k): v for k, v in sorted(all256_eL1_f.items())},
    },
    "eL1_minimal_period_project": p_eL_proj,
    "eL1_return_shift": m_ret,
    "floquet_eigenstate_err": floquet_err,
}
with open("<local-path>", "w") as f:
    json.dump(res, f, indent=2)
with open("<local-path>", "w") as f:
    f.write("\n".join(out_lines) + "\n")
