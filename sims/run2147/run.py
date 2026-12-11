"""run2147: the full hop (run 2142 arm A; CRY-1657, CRY-1815) decomposed on W_12's eigenvectors.
Q3: what the 28 pure-tone roots do.  Q5: what the stretch is, seen from one source.
Exact integers / rationals (sympy, Python ints) where said; mpmath 50 digits for the eigenvectors; floats for shapes."""
from common import *
import sympy, math, itertools
from collections import Counter, defaultdict
from mpmath import mp, mpf, matrix as mpm
mp.dps = 50
RES = {}
O = lambda M: np.array(M, dtype=object)
I12 = np.eye(12, dtype=object)
J = lambda o: json.loads(json.dumps(o, default=lambda v: float(v) if isinstance(v, (np.floating, mpf)) else (int(v) if isinstance(v, np.integer) else str(v))))

# ---------------------------------------------------------------- the step (as run 2142 arm A)
def Tmat(j):
    M = np.zeros((12, 12), dtype=object)
    M[:8, :8] = LOOP
    M[8:, 8:] = np.eye(4, dtype=np.int64)
    row = np.zeros(12, dtype=object)
    row[:8] = -(THROW @ LOOP)
    for k in range(4):
        if k != j:
            row[8 + k] = 1
    H = np.zeros((12, 12), dtype=object)
    H[:8, :] = np.outer(TH, row)
    H[8 + j, :] = row
    return M + H
T = [Tmat(j) for j in range(4)]
P = np.zeros((12, 12), dtype=object)                  # the links' turn n1 -> n2 -> n3 -> n4 -> n1, E8 fixed
P[:8, :8] = np.eye(8, dtype=np.int64)
for k in range(4):
    P[8 + (k + 1) % 4, 8 + k] = 1
Pinv = P.T
W12 = Pinv @ T[0]                                     # E12's Coxeter turn (run 2142 A0, checked there against core)
G = np.zeros((12, 12), dtype=object)                  # Gram on (a, x): E8 + (1 - J)
G[:8, :8] = C8
G[8:, 8:] = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
# re-check here: core's E12 Coxeter turn, the frame identity, isometry
toE12 = np.zeros((12, 12), dtype=object); toE12[:8, :8] = np.eye(8, dtype=np.int64); toE12[:, 8:] = LINKS.T
fromE12 = O([[int(v) for v in row] for row in sympy.Matrix(toE12.tolist()).inv().tolist()])
def simple(k):
    e = np.zeros(12, dtype=object); e[k - 1] = 1
    return I12 - np.outer(e, e @ O(C12))
cox = I12
for k in (4, 2, 3, 5, 1, 6, 7, 8, 9, 10, 11, 12):
    cox = simple(k) @ cox
ok_core = bool((fromE12 @ cox @ toE12 == W12).all())
ok_gram = bool((toE12.T @ O(C12) @ toE12 == G).all())
ok_iso = bool((W12.T @ G @ W12 == G).all() and all((T[j].T @ G @ T[j] == G).all() for j in range(4)))
MT = [I12]; WP = [I12]; PP = [I12]
NT = 240
ok_frame = True
for t in range(NT):
    MT.append(T[t % 4] @ MT[-1]); WP.append(W12 @ WP[-1]); PP.append(P @ PP[-1])
    ok_frame &= bool((MT[-1] == PP[-1] @ WP[-1]).all())
x_ = sympy.symbols('x')
cp = sympy.factor(sympy.Matrix(W12.tolist()).charpoly(x_).as_expr())
SAL = x_**10 - x_**8 - x_**5 - x_**2 + 1
PH3 = x_**2 + x_ + 1
ok_cp = sympy.expand(cp - SAL * PH3) == 0
sal_irred = sympy.Poly(SAL, x_).is_irreducible
RES['setup'] = dict(W12_equals_core_coxeter_turn=ok_core, gram_is_E8_plus_1_minus_J=ok_gram, isometry=ok_iso,
                    t_ticks_equal_P_t_W12_t_to_240=bool(ok_frame), charpoly=str(cp), charpoly_is_Phi3_times_Salem=bool(ok_cp),
                    salem_factor_irreducible_over_Q=bool(sal_irred))
progress('setup', 'conventions', f"W12 = core's turn: {ok_core}; isometry {ok_iso}; t ticks = P^t W12^t (t<=240): {ok_frame}; charpoly {cp}; Salem factor irreducible: {sal_irred}")

# ---------------------------------------------------------------- exact projectors: the A2 plane (ker of W^2 + W + 1)
Ws = sympy.Matrix(W12.tolist())
def polyW(p):
    co = sympy.Poly(p, x_).all_coeffs()
    M = sympy.zeros(12)
    for c in co:
        M = M * Ws + c * sympy.eye(12)
    return M
u_, w_, g_ = sympy.gcdex(SAL, PH3, x_)                # u SAL + w PH3 = 1
P3s = polyW(sympy.expand(u_ * SAL))                   # exact rational projector on ker(W^2+W+1) along the Salem block
assert P3s * P3s == P3s and P3s.rank() == 2
N3 = polyW(PH3)
ker = N3.nullspace()
B = []
for v in ker:
    den = sympy.ilcm(*[sympy.Rational(c).q for c in v]); vv = [int(c * den) for c in v]
    g = math.gcd(*vv); B.append([c // g for c in vv])
B = O(B)                                              # 2 x 12 integer
minors = [int(B[0][i] * B[1][k] - B[0][k] * B[1][i]) for i in range(12) for k in range(i + 1, 12)]
sat = math.gcd(*minors)
if sat != 1:                                          # saturate (rank 2): reduce by brute search
    cand = []
    for a in range(-sat, sat + 1):
        for b in range(-sat, sat + 1):
            v = a * B[0] + b * B[1]
            if (a or b) and all(int(c) % sat == 0 for c in v):
                cand.append(O([int(c) // sat for c in v]))
    B = O([B[0], cand[0]]) if cand else B
    for c in cand:
        m = [int(B[0][i] * c[k] - B[0][k] * c[i]) for i in range(12) for k in range(i + 1, 12)]
        if math.gcd(*m) == 1:
            B = O([B[0], c]); break
    minors = [int(B[0][i] * B[1][k] - B[0][k] * B[1][i]) for i in range(12) for k in range(i + 1, 12)]
    sat = math.gcd(*minors)
gram_plane = (B @ G @ B.T).tolist()
gram_plane_e8 = (B[:, :8] @ O(C8) @ B[:, :8].T).tolist()
gram_plane_links = (B[:, 8:] @ G[8:, 8:] @ B[:, 8:].T).tolist()
# enumerate plane vectors: E8 part a root? E8 part a difference of two roots?  (E8-part form is positive definite on the plane)
ROOTSET = set(tuple(int(v) for v in r) for r in e8.ROOTS)
plane = []
RNG = 12
for a in range(-RNG, RNG + 1):
    for b in range(-RNG, RNG + 1):
        if a == 0 and b == 0: continue
        v = a * B[0] + b * B[1]
        n8 = int(v[:8] @ O(C8) @ v[:8]); nt = int(v @ G @ v); qx = int(v[8:] @ G[8:, 8:] @ v[8:])
        plane.append((n8, nt, qx, a, b, tuple(int(c) for c in v)))
plane.sort()
min_n8_outside = min(p[0] for p in plane if max(abs(p[3]), abs(p[4])) == RNG)
roots_in_plane = [p for p in plane if p[0] == 2]
def root_differences(e):
    e = tuple(e); out = []
    for r in e8.ROOTS:
        s = tuple(r[i] + e[i] for i in range(8))
        if s in ROOTSET: out.append((r, s))
    return out
pair_seps = []
for p in plane:
    if p[0] <= 8 and p[0] > 0:
        rd = root_differences(p[5][:8])
        if rd: pair_seps.append(dict(E8_norm=p[0], total_norm=p[1], q_of_pixel_offset=p[2], pixel_offset=list(p[5][8:]), E8_difference=list(p[5][:8]), number_of_root_pairs=len(rd), example=[list(rd[0][0]), list(rd[0][1])]))
# does the plane meet the pure-link lattice or pure E8?
pure_link = sympy.Matrix(B[:, :8].tolist()).rank() < 2
pure_e8 = sympy.Matrix(B[:, 8:].tolist()).rank() < 2
RES['A2_plane'] = dict(basis=[[int(c) for c in b] for b in B], saturated=(sat == 1), gram=gram_plane, gram_E8_part=gram_plane_e8, gram_link_part=gram_plane_links,
                       norms_E8_total_q_smallest=[list(p[:3]) for p in plane[:8]], enumerated_coefficients_up_to=RNG, least_E8_norm_on_the_enumeration_edge=min_n8_outside,
                       states_with_E8_part_a_root=len(roots_in_plane), contains_a_pure_pixel_offset=bool(pure_link), contains_a_pure_E8_vector=bool(pure_e8),
                       separations_between_two_root_states_in_the_plane=pair_seps[:12], number_of_such_separations=len(pair_seps))
progress('exact', 'A2 plane', f"ker(W^2+W+1): rank 2, saturated {sat == 1}, Gram {gram_plane}, E8 part {gram_plane_e8}, link part {gram_plane_links}; "
         f"states with E8 part a root: {len(roots_in_plane)}; separations of two root states in the plane: {len(pair_seps)}")

# exact: which integer vectors have no growing part: v in ker N3.  All 240 roots at x = 0; all pixel offsets
N3o = O(N3.tolist())
roots12 = np.zeros((240, 12), dtype=object); roots12[:, :8] = R
nz_roots = int(sum(bool((N3o @ roots12[i]).any()) for i in range(240)))
link_block_rank = sympy.Matrix(N3o[:, 8:].tolist()).rank()          # 4 = no pixel offset (0, k) != 0 is killed
e8_block_rank = sympy.Matrix(N3o[:, :8].tolist()).rank()
RES['exact_no_growth'] = dict(statement="for an INTEGER (or rational) v: c_+(v) = 0  <=>  c_-(v) = 0  <=>  (W^2 + W + 1) v = 0 (Salem factor irreducible: Galois)",
                              roots_at_x0_not_in_plane=nz_roots, rank_of_N3_on_pixel_offsets=int(link_block_rank), rank_of_N3_on_E8=int(e8_block_rank))
progress('exact', 'c+ nonzero', f"(W^2+W+1)(a,0) != 0 for {nz_roots} of 240 roots; rank on pixel offsets {link_block_rank} of 4, on E8 {e8_block_rank} of 8")

# ---------------------------------------------------------------- eigenvectors, 50 digits
Wm = mpm([[mpf(int(v)) for v in row] for row in W12.tolist()])
Gm = mpm([[mpf(int(v)) for v in row] for row in G.tolist()])
rho = mp.findroot(lambda z: z**10 - z**8 - z**5 - z**2 + 1, mpf('1.26'))
def nullvec(lam):
    A = Wm - lam * mp.eye(12)
    # solve with last link coordinate fixed: find v with v[8] = 1
    idx = [i for i in range(12) if i != 8]
    A2 = mpm(11, 11); b = mpm(11, 1)
    rows = list(range(11))                             # drop the last equation
    for r_, r in enumerate(rows):
        for c_, c in enumerate(idx):
            A2[r_, c_] = A[r, c]
        b[r_] = -A[r, 8]
    s = mp.lu_solve(A2, b)
    v = mpm(12, 1); v[8] = 1
    for c_, c in enumerate(idx): v[c] = s[c_]
    return v
vp = nullvec(rho); vm = nullvec(1 / rho)
res_p = max(abs(c) for c in (Wm * vp - rho * vp)); res_m = max(abs(c) for c in (Wm * vm - vm / rho))
form = lambda a, b: (a.T * Gm * b)[0]
Nn = form(vp, vm)
lp = (Gm * vm).T / Nn; lm = (Gm * vp).T / Nn           # c_+(v) = lp v, c_-(v) = lm v
up = [vp[8 + k] for k in range(4)]; um = [vm[8 + k] for k in range(4)]
SPACE = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
qM = lambda x: sum(c * c for c in x) - sum(x) ** 2
f = lambda v: [float(c) for c in v]
up_f = np.array(f(up)); um_f = np.array(f(um))
ev = np.linalg.eigvals(np.array(W12.tolist(), dtype=float))
angles = sorted(set(round(abs(math.atan2(e.imag, e.real)) / (2 * math.pi), 6) for e in ev if abs(abs(e) - 1) < 1e-8))
RES['eigen'] = dict(rho=str(rho)[:24], ln_rho=float(mp.log(rho)), residuals=[float(res_p), float(res_m)],
                    v_plus_link_part=f(up), is_1_rho_rho2_rho3=bool(max(abs(up[k] - rho**k) for k in range(4)) < mpf(10)**-40),
                    v_minus_link_part=f(um), is_1_over_rho_powers=bool(max(abs(um[k] - rho**-k) for k in range(4)) < mpf(10)**-40),
                    v_plus_null_for_E12=float(form(vp, vp)), v_minus_null_for_E12=float(form(vm, vm)), v_plus_dot_v_minus=float(Nn),
                    v_plus_E8_norm=float((vp[:8, 0].T * Gm[:8, :8] * vp[:8, 0])[0]), v_plus_q_of_link_part=float(qM(up)),
                    v_minus_q_of_link_part=float(qM(um)),
                    growing_line_T=float(sum(up)), growing_line_space_xyz=(up_f @ SPACE).tolist(),
                    growing_line_space_cosines=sorted((np.abs(up_f @ SPACE) / np.linalg.norm(up_f @ SPACE)).tolist(), reverse=True),
                    speed_space_over_T=float(np.linalg.norm(up_f @ SPACE) / abs(up_f.sum())),
                    speed_against_a_links_sqrt3_over_2=float(np.linalg.norm(up_f @ SPACE) / abs(up_f.sum()) / (math.sqrt(3) / 2)),
                    speed_against_light_one_half=float(np.linalg.norm(up_f @ SPACE) / abs(up_f.sum()) / 0.5),
                    unit_circle_angles_in_turns=angles, eigenvalues_on_unit_circle=int(sum(abs(abs(e) - 1) < 1e-8 for e in ev)),
                    growth=dict(per_tick=float(rho), per_4_ticks=float(rho**4), per_day_30=float(rho**30), per_60=float(rho**60), per_120=float(rho**120),
                                ln_per_tick=float(mp.log(rho)), ln_per_day=float(30 * mp.log(rho)), doubling_ticks=float(mp.log(2) / mp.log(rho)),
                                hubble_per_tick_rho_minus_1=float(rho - 1)))
progress('eigen', 'W12', f"rho = {str(rho)[:16]}; v+ links {np.round(up_f, 5).tolist()}, v- links {np.round(um_f, 5).tolist()}; <v+,v+> = {float(form(vp, vp)):.1e}; "
         f"q(link part of v+) = {float(qM(up)):.5f} (time-like), E8 norm {RES['eigen']['v_plus_E8_norm']:.5f}; angles {angles}")

# float projectors
Wf = np.array(W12.tolist(), dtype=float); Pf = np.array(P.tolist(), dtype=float)
vpf = np.array(f(vp)); vmf = np.array(f(vm)); lpf = np.array(f(lp)); lmf = np.array(f(lm))
Pplus = np.outer(vpf, lpf); Pminus = np.outer(vmf, lmf)
P3f = np.array(P3s.tolist(), dtype=float)
PUf = np.eye(12) - Pplus - Pminus - P3f               # the 8 Salem directions on the unit circle
Gf = np.array(G.tolist(), dtype=float)
cplus = lambda v: sum(lp[k] * mpf(int(v[k])) for k in range(12))
cminus = lambda v: sum(lm[k] * mpf(int(v[k])) for k in range(12))

# ---------------------------------------------------------------- Q3: classes of roots by the Fourier parts of the thirty bits
WTo = O(WT)
bits = np.zeros((240, 31), dtype=np.int64)            # g_t = <W^t a, theta>, t = 0..30
cur = R.copy()
for t in range(31):
    bits[:, t] = cur @ THROW
    cur = cur @ WT.T
assert (bits[:, 0] == bits[:, 30]).all()
g = bits[:, :30]
def flat(gr, m):                                      # no component of period m: the sums over residues mod m are equal
    s = [int(gr[r::m].sum()) for r in range(m)]
    return len(set(s)) == 1
cls = []
for i in range(240):
    fsum = int(g[i].sum()); h2 = not flat(g[i], 2); h3 = not flat(g[i], 3); h5 = not flat(g[i], 5)
    if fsum == 0 and h2 and not h3 and not h5: c = 'pure2'
    elif fsum == 0 and h3 and not h2 and not h5: c = 'pure3'
    elif fsum == 0 and h5 and not h2 and not h3: c = 'pure5'
    else: c = 'mixed'
    cls.append(c)
cls = np.array(cls)
EQ = [(int((g[i] == 0).sum()), int((g[i] != 0).sum())) for i in range(240)]
pure2_is_u2 = sorted(tuple(int(v) for v in R[i]) for i in np.nonzero(cls == 'pure2')[0]) == sorted([tuple(U2), tuple(-U2)])
RES['classes'] = dict(pure_counts=dict(Counter(cls.tolist())), pure2_is_plus_minus_u2=bool(pure2_is_u2),
                      counts_class_of_pure=dict(pure2=sorted(set(EQ[i] for i in np.nonzero(cls == 'pure2')[0])), pure3=sorted(set(EQ[i] for i in np.nonzero(cls == 'pure3')[0])),
                                                pure5=sorted(set(EQ[i] for i in np.nonzero(cls == 'pure5')[0]))),
                      counts_classes_all=dict(Counter(str(e) for e in EQ)))
progress('Q3', 'classes', f"{dict(Counter(cls.tolist()))}; pure2 = +-u2: {pure2_is_u2}; counts of pure: {RES['classes']['counts_class_of_pure']}")

# ---- c_+ for all 240 at x = 0; the closed form by the bits (CRY-1760 reproduced): W12 (a, 0) = (W a, g_1 n_4)
cp0 = [cplus(roots12[i]) for i in range(240)]; cm0 = [cminus(roots12[i]) for i in range(240)]
n4 = np.zeros(12, dtype=object); n4[11] = 1
ok_first = all(bool((W12 @ roots12[i] == np.concatenate([WTo @ O(R[i]), [0, 0, 0, int(bits[i, 1])]])).all()) for i in range(240))
kap = cplus(n4)
gen = [kap * sum(mpf(int(bits[i, t])) * rho**(-t) for t in range(1, 31)) / (1 - rho**-30) for i in range(240)]
gen_err = max(abs(gen[i] - cp0[i]) for i in range(240))
kapm = cminus(n4)
genm = [kapm * sum(mpf(int(bits[i, t])) * rho**(t) for t in range(1, 31)) / (1 - rho**30) for i in range(240)]
genm_err = max(abs(genm[i] - cm0[i]) for i in range(240))
# closed forms for the pure tones
closed = {}; closed_err = mpf(0)
for i in range(240):
    if cls[i] == 'pure2':
        e = int(bits[i, 1]); val = kap * e / (rho + 1); desc = f"{e:+d} kappa/(rho+1)"
    elif cls[i] == 'pure3':
        b = [int(v) for v in bits[i, 1:4]]; val = kap * (b[0] * rho**2 + b[1] * rho + b[2]) / (rho**3 - 1); desc = f"kappa ({b[0]} rho^2 + {b[1]} rho + {b[2]})/(rho^3-1)"
    elif cls[i] == 'pure5':
        b = [int(v) for v in bits[i, 1:6]]; val = kap * sum(b[k] * rho**(4 - k) for k in range(5)) / (rho**5 - 1); desc = f"kappa ({b} . (rho^4..1))/(rho^5-1)"
    else: continue
    closed_err = max(closed_err, abs(val - cp0[i])); closed[i] = desc
cp0f = np.array(f(cp0)); cm0f = np.array(f(cm0))
# bounded parts (norms in the form; the unit part is positive definite)
def parts(v):
    v = np.array([float(int(c)) for c in v])
    u = PUf @ v; t3 = P3f @ v
    return float(u @ Gf @ u), float(t3 @ Gf @ t3)
un = np.array([parts(roots12[i]) for i in range(240)])
ident = np.abs(2 * cp0f * cm0f * float(Nn) + un[:, 0] + un[:, 1] - 2).max()      # 2 = 2 c+ c- <v+,v-> + |u|^2 + |t3|^2
# ---- exact paths, 240 ticks, x = 0
V = np.zeros((NT + 1, 240, 12), dtype=object); V[0] = roots12
for t in range(NT):
    V[t + 1] = V[t] @ T[t % 4].T
C8o = O(C8)
aa = np.array([[int(V[t, i, :8] @ C8o @ V[t, i, :8]) for i in range(240)] for t in range(61)], dtype=object)
last_root = np.array([max(t for t in range(61) if aa[t, i] == 2) for i in range(240)])
first_move = np.array([next(t for t in range(61) if any(V[t, i, 8:] != 0)) for i in range(240)])
Tt = lambda v: int(sum(v[8:]))
def late_ratio(i, t=200):
    """exact state against c_+ rho^t P^t v_+: relative size of the rest."""
    v = np.array([float(int(c)) for c in V[t, i]]); pred = float(cp0[i] * rho**t) * (np.linalg.matrix_power(Pf, t % 4) @ vpf)
    return float(np.abs(v - pred).max() / np.abs(pred).max())
late = max(late_ratio(i) for i in range(240))
groups = {'pure2': np.nonzero(cls == 'pure2')[0], 'pure3': np.nonzero(cls == 'pure3')[0], 'pure5': np.nonzero(cls == 'pure5')[0], 'mixed': np.nonzero(cls == 'mixed')[0]}
for e in sorted(set(EQ)):
    groups[f"counts{e}"] = np.array([i for i in range(240) if EQ[i] == e])
rank_abs = np.argsort(np.argsort(np.abs(cp0f)))       # 0 = smallest |c+|
def gstat(ix):
    a = np.abs(cp0f[ix])
    return dict(n=int(len(ix)), abs_c_plus_min=float(a.min()), abs_c_plus_mean=float(a.mean()), abs_c_plus_max=float(a.max()),
                abs_c_plus_distinct=sorted(set(np.round(a, 8).tolist())) if len(ix) <= 30 else None,
                forward_c_plus_positive=int((cp0f[ix] > 0).sum()), rank_of_abs_c_plus_among_240=[int(rank_abs[ix].min()), int(rank_abs[ix].max())],
                abs_c_minus_mean=float(np.abs(cm0f[ix]).mean()),
                last_tick_E8_part_a_root=dict(Counter(last_root[ix].tolist())), last_root_mean=float(last_root[ix].mean()),
                first_tick_moved=dict(Counter(first_move[ix].tolist())),
                unit_circle_norm_mean=float(un[ix, 0].mean()), A2_plane_norm_mean=float(un[ix, 1].mean()), A2_plane_norm_values=sorted(set(np.round(un[ix, 1], 8).tolist()))[:8])
RES['Q3_x0'] = dict(c_plus_nonzero_all_240_exact=(nz_roots == 240), min_abs_c_plus=float(np.abs(cp0f).min()), max_abs_c_plus=float(np.abs(cp0f).max()),
                    distinct_abs_c_plus=len(set(np.round(np.abs(cp0f), 12).tolist())), positive=int((cp0f > 0).sum()), negative=int((cp0f < 0).sum()),
                    first_turn_is_Wa_and_bit_on_n4=bool(ok_first), kappa_c_plus_of_n4=float(kap),
                    c_plus_is_kappa_sum_bits_rho_minus_t_error=float(gen_err), c_minus_same_with_rho_inverse_error=float(genm_err),
                    pure_tone_closed_forms_error=float(closed_err), closed_forms={int(i): [cls[i], closed[i], float(cp0f[i])] for i in closed},
                    norm_identity_2_equals_2cpcmN_plus_unit_plus_A2_error=float(ident),
                    late_state_equals_c_plus_rho_t_P_t_v_plus_rel_error_t200_max=late,
                    groups={k: gstat(v) for k, v in groups.items()})
progress('Q3', 'x = 0', f"c+ != 0 for all 240 (exact); |c+| in [{np.abs(cp0f).min():.4f}, {np.abs(cp0f).max():.4f}]; bits formula error {float(gen_err):.1e}; "
         f"pure closed forms error {float(closed_err):.1e}; " + "; ".join(f"{k}: |c+| mean {RES['Q3_x0']['groups'][k]['abs_c_plus_mean']:.4f}, last root {RES['Q3_x0']['groups'][k]['last_root_mean']:.1f}" for k in ('pure2', 'pure3', 'pure5', 'mixed')))

# ---- paths of the 28 (T; x, y, z) and plate (layout i), turning frame and fixed frame, ticks 0..16 and later
def describe(v, t):
    x = np.array([int(c) for c in v[8:]], dtype=object)
    xf = np.array([int(c) for c in (PP[(-t) % 4] @ v)[8:]], dtype=object)      # fixed frame: P^-t
    sp2 = [int(c) for c in (x @ O((SPACE * 2).astype(int)))]
    return dict(t=t, links=[int(c) for c in x], T=int(sum(x)), space_times_2=sp2, plate_i=[int(c) for c in x @ O(LAYOUTS[0])],
                q=int(qM([int(c) for c in x])), aa=int(v[:8] @ C8o @ v[:8]), links_fixed_frame=[int(c) for c in xf])
paths = {}
for name in ('pure2', 'pure3', 'pure5'):
    for i in groups[name]:
        paths[int(i)] = dict(cls=name, root=[int(c) for c in R[i]], bits=[int(b) for b in bits[i, 1:31]], c_plus=float(cp0f[i]), c_minus=float(cm0f[i]),
                             path=[describe(V[t, i], t) for t in list(range(0, 17)) + [20, 24, 30, 40, 60]])
RES['Q3_paths_28'] = paths
# speeds: space step / T step over a 4-tick window late, for pure and others
def speed(i, t0=120):
    d = np.array([float(int(c)) for c in (V[t0 + 4, i] - V[t0, i])[8:]])
    return float(np.linalg.norm(d @ SPACE) / abs(d.sum()))
sp = np.array([speed(i) for i in range(240)])
# early motion of the pure: displacement, T, |space| at ticks 4, 8, 12, 30
def early(ix, t):
    out = []
    for i in ix:
        x = np.array([float(int(c)) for c in V[t, i, 8:]]); out.append((abs(x.sum()), np.linalg.norm(x @ SPACE)))
    out = np.array(out); return dict(mean_abs_T=float(out[:, 0].mean()), mean_abs_space=float(out[:, 1].mean()), still_at_x0=int((out.sum(1) == 0).sum()))
RES['Q3_motion'] = dict(late_speed_space_over_T_window_120_124=dict(min=float(sp.min()), max=float(sp.max())),
                        early={k: {str(t): early(groups[k], t) for t in (1, 2, 3, 4, 8, 12, 16, 30)} for k in ('pure2', 'pure3', 'pure5', 'mixed')})
progress('Q3', 'paths', f"late speed |space|/|T| over ticks 120..124: {sp.min():.6f} .. {sp.max():.6f}; pure3 at tick 4: {RES['Q3_motion']['early']['pure3']['4']}; pure5 at tick 8: {RES['Q3_motion']['early']['pure5']['8']}")

# ---- other start pixels
X0 = {'null n1 (1,0,0,0)': (1, 0, 0, 0), 'null n3 (0,0,1,0)': (0, 0, 1, 0), 'null 2 n2 (0,2,0,0)': (0, 2, 0, 0),
      'time-like (1,1,0,0)': (1, 1, 0, 0), 'time-like (1,1,1,1) pure T': (1, 1, 1, 1), 'time-like (-1,-1,-1,-1)': (-1, -1, -1, -1),
      'space-like x axis (1,1,-1,-1)': (1, 1, -1, -1), 'space-like y axis (1,-1,1,-1)': (1, -1, 1, -1), 'space-like z axis (1,-1,-1,1)': (1, -1, -1, 1),
      'space-like (1,-1,0,0)': (1, -1, 0, 0), 'far time-like (5,5,5,5)': (5, 5, 5, 5), 'far space-like (7,7,-7,-7)': (7, 7, -7, -7)}
starts = {}
for name, x0 in X0.items():
    v0 = roots12.copy(); v0[:, 8:] = O(x0)
    c = np.array([float(cplus(v0[i])) for i in range(240)])
    off = np.zeros(12, dtype=object); off[8:] = O(x0)
    # E8 part stays a root while q(x) = q(x0)... count ticks the E8 part is a root (only possible when a.a = 2 - q(x) + q(x0) = 2)
    Vx = v0.copy(); nroot = []
    lastr = np.zeros(240, dtype=int)
    for t in range(1, 41):
        Vx = Vx @ T[(t - 1) % 4].T
        isr = np.array([int(Vx[i, :8] @ C8o @ Vx[i, :8]) == 2 for i in range(240)])
        lastr[isr] = t
    starts[name] = dict(x0=list(x0), q=int(qM(x0)), T=int(sum(x0)), space_times_2=[int(c_) for c_ in O(x0) @ O((SPACE * 2).astype(int))],
                        c_plus_of_the_pixel_alone=float(cplus(off)), c_minus_of_the_pixel_alone=float(cminus(off)),
                        min_abs_c_plus_over_240=float(np.abs(c).min()), which_root_min=[int(v) for v in R[int(np.abs(c).argmin())]], class_of_min=str(cls[int(np.abs(c).argmin())]),
                        forward=int((c > 0).sum()), backward=int((c < 0).sum()),
                        exact_none_in_the_A2_plane=bool(all((N3o @ v0[i]).any() for i in range(240))),
                        pure_abs_c_plus={k: [float(np.abs(c[groups[k]]).min()), float(np.abs(c[groups[k]]).max())] for k in ('pure2', 'pure3', 'pure5', 'mixed')},
                        last_tick_E8_part_a_root_mean={k: float(lastr[groups[k]].mean()) for k in ('pure2', 'pure3', 'pure5', 'mixed')})
RES['Q3_other_pixels'] = starts
progress('Q3', 'other pixels', "; ".join(f"{k.split(' (')[0]}: c+(pixel) {v['c_plus_of_the_pixel_alone']:+.3f}, fwd {v['forward']}" for k, v in starts.items()))

# ---- the non-growing set
# real: hyperplane <v, v_-> = 0; bounded both ways: orthogonal to v_+ and v_- (10 dim, positive definite)
Gperp = np.linalg.eigvalsh((np.eye(12) - Pplus - Pminus).T @ Gf @ (np.eye(12) - Pplus - Pminus))
# a real chronon without growth at pixel x: a in E8 (x) R with <a, k+> = -c+(0, x): exists for every x; with a.a = 2: a sphere's slice
kplus = lpf[:8]; kminus = lmf[:8]                     # c+(a, 0) = kplus . a
C8f = np.array(C8, dtype=float)
kp_dual = np.linalg.solve(C8f, kplus)                 # c+(a,0) = <a, kp_dual>
kp_norm = float(kp_dual @ C8f @ kp_dual)
# bounded part: does it travel? the largest link coordinate of the unit-circle part over 20000 ticks for the 240
PBf = PUf + P3f
U0 = PBf @ np.array(roots12.tolist(), dtype=float).T          # 12 x 240
cur = U0.copy(); mx = 0.0; mxT = 0.0; mxS = 0.0; drift = []
for t in range(1, 20001):
    cur = PBf @ (Wf @ cur)                             # re-projected every tick (floats leak onto v_+ otherwise)
    x = cur[8:]; mx = max(mx, np.abs(x).max()); mxT = max(mxT, np.abs(x.sum(0)).max()); mxS = max(mxS, np.linalg.norm(SPACE.T @ x, axis=0).max())
num_drift = float(np.abs(cur).max())
# near returns of the unit-circle part: max_k |exp(2 pi i n theta_k) - 1| over the five angles
th = np.array(sorted(set(abs(math.atan2(e.imag, e.real)) for e in ev if abs(abs(e) - 1) < 1e-8)))
def miss(n, with_third=True):
    a = th if with_third else np.array([t_ for t_ in th if abs(t_ - 2 * math.pi / 3) > 1e-6])
    return float(np.abs(np.exp(1j * n * a) - 1).max())
ns = np.arange(1, 1000001)
allmiss = np.abs(np.exp(1j * np.outer(ns, th)) - 1).max(1)
best = [(int(ns[k]), float(allmiss[k])) for k in np.argsort(allmiss)[:5]]
RES['no_growth_set'] = dict(real_non_growing_hyperplane_dim=11, bounded_both_ways_dim=10,
                            form_on_bounded_part_eigenvalues=[round(float(e), 6) for e in Gperp],
                            integer_vectors_without_growth="the rank-2 lattice ker(W^2 + W + 1) only (exact; Galois)",
                            k_plus_E8_norm=kp_norm,
                            real_chronon_condition="<a, k> = -c_+(0, x): a hyperplane of E8 (x) R for every pixel; no root on it at x = 0 or at any integer pixel",
                            unit_part_of_the_240_over_20000_ticks=dict(max_abs_link_coordinate=mx, max_abs_T=mxT, max_space_radius=mxS),
                            return_miss_at={str(n): miss(n) for n in (3, 4, 12, 30, 60, 120, 240)}, best_returns_to_1e6=best,
                            salem_part_period="none: the eight Salem conjugates on the unit circle are not roots of unity (irreducible, non-cyclotomic factor)",
                            A2_part_period_fixed_frame=3, A2_part_period_turning_frame=12)
progress('Q3', 'no-growth set', f"bounded part of the 240 over 20000 ticks: |x| <= {mx:.3f}, |T| <= {mxT:.3f}, |space| <= {mxS:.3f}; return miss at 30, 60, 120: "
         f"{miss(30):.3f}, {miss(60):.3f}, {miss(120):.3f}; best to 1e6: {best[:2]}")
save('Q3', RES)

# ================================================================ Q5
Q5 = {}
SEP = {'link n1': (1, 0, 0, 0), 'link n2': (0, 1, 0, 0), 'link n3': (0, 0, 1, 0), 'link n4': (0, 0, 0, 1), 'time (1,1,1,1)': (1, 1, 1, 1),
       'x axis (1,1,-1,-1)': (1, 1, -1, -1), 'y axis (1,-1,1,-1)': (1, -1, 1, -1), 'z axis (1,-1,-1,1)': (1, -1, -1, 1),
       'layout i dropped (1,0,1,0)': (1, 0, 1, 0), 'layout i dropped (0,1,0,1)': (0, 1, 0, 1), 'layout i kept (1,0,-1,0)': (1, 0, -1, 0), 'layout i kept (0,1,0,-1)': (0, 1, 0, -1),
       'layout i kept one pixel = n1': (1, 0, 0, 0), '3 n1': (3, 0, 0, 0), 'x axis x 5': (5, 5, -5, -5)}
GM = np.eye(4) - np.ones((4, 4))
func = (GM @ um_f) / float(Nn)                        # c_+(0, k) = func . k
func_exact_check = max(abs(float(cplus(np.concatenate([np.zeros(8, dtype=object), O(e)]))) - func @ np.array(e)) for e in np.eye(4, dtype=int).tolist())
# (a) linearity, exact
import random
random.seed(7)
ok_lin = True; n_pairs = 0; ok_int = True
for _ in range(400):
    i, k = random.randrange(240), random.randrange(240)
    xa = O([random.randint(-6, 6) for _ in range(4)]); xb = O([random.randint(-6, 6) for _ in range(4)])
    A = np.concatenate([O(R[i]), xa]); Bv = np.concatenate([O(R[k]), xb])
    for t in (1, 2, 3, 4, 7, 30, 60, 120):
        d = MT[t] @ Bv - MT[t] @ A
        ok_lin &= bool((d == MT[t] @ (Bv - A)).all())
        ok_int &= int(d @ G @ d) == int((Bv - A) @ G @ (Bv - A))
    n_pairs += 1
sep_rows = {}
for name, k in SEP.items():
    d0 = np.concatenate([np.zeros(8, dtype=object), O(k)])
    c = float(cplus(d0)); cm_ = float(cminus(d0))
    u = (PUf + P3f) @ np.array([float(int(v)) for v in d0])
    dd = [MT[t] @ d0 for t in (160, 200, 240)]
    size = [max(abs(int(v)) for v in d[8:]) for d in dd]
    rate = math.exp((math.log(size[2]) - math.log(size[0])) / 80)
    # late: d(t) / (c rho^t P^t v+)
    pred = c * float(rho**200) * (np.linalg.matrix_power(Pf, 0) @ vpf)
    rel = float(np.abs(np.array([float(int(v)) for v in dd[1]]) - pred).max() / np.abs(pred).max())
    sep_rows[name] = dict(k=list(k), q=int(qM(k)), T=int(sum(k)), c_plus=c, c_minus=cm_, bounded_part_norm=float(u @ Gf @ u), interval_kept=int(dd[2] @ G @ dd[2]) == int(qM(k)),
                          growth_per_tick_160_240=rate, late_state_over_c_plus_rho_t_v_plus_rel_error_t200=rel,
                          early_link_separation={str(t): [int(v) for v in (MT[t] @ d0)[8:]] for t in (1, 2, 3, 4, 8, 12)},
                          early_E8_part_norm={str(t): int((MT[t] @ d0)[:8] @ C8o @ (MT[t] @ d0)[:8]) for t in (1, 2, 3, 4, 8, 12)})
# kernel hyperplane in pixel space: k with func . k = 0: the form on it
hb = np.linalg.svd(func.reshape(1, 4))[2][1:]          # 3 x 4 basis of the hyperplane
hyp_form = np.linalg.eigvalsh(hb @ GM @ hb.T)
# integer k with small |c+|: best over a box
best_k = sorted(((abs(float(func @ np.array(k))), k) for k in itertools.product(range(-6, 7), repeat=4) if any(k)))[:5]
# different roots at the same pixel and at different pixels
dr = []
for (i, k) in [(0, 1), (0, 5), (10, 200), (int(groups['pure3'][0]), int(groups['pure3'][1])), (int(groups['pure5'][0]), int(groups['pure2'][0]))]:
    d0 = np.concatenate([O(R[k] - R[i]), np.zeros(4, dtype=object)])
    dr.append(dict(roots=[[int(v) for v in R[i]], [int(v) for v in R[k]]], c_plus_of_difference=float(cplus(d0)), equals_difference_of_c_plus=bool(abs(cplus(d0) - (cp0[k] - cp0[i])) < mpf(10)**-40)))
# opposite roots at one pixel: d = 2a
Q5['a_separation'] = dict(linear_exact_pairs=n_pairs, d_t_equals_M_t_d_0=bool(ok_lin), E12_interval_of_the_separation_constant=bool(ok_int),
                          c_plus_functional_on_pixel_offsets=func.tolist(), functional_is_GM_u_minus_over_N_check=float(func_exact_check),
                          functional_formula="c_+(0, k) = <k, u_->_M / <v_+, v_->,  u_- = (1, 1/rho, 1/rho^2, 1/rho^3),  <k, u>_M = k.u - (sum k)(sum u)",
                          non_receding_pixel_separations_form_eigenvalues=[float(e) for e in hyp_form],
                          no_integer_pixel_offset_without_recession_exact=(int(link_block_rank) == 4),
                          smallest_abs_c_plus_integer_offsets_in_box_6=[[v, list(k)] for v, k in best_k],
                          separations=sep_rows, different_roots=dr)
progress('Q5', '(a) separations', f"d(t) = M_t d(0) exact on {n_pairs} pairs: {ok_lin}; <d,d> constant: {ok_int}; c+(0,k) = {np.round(func, 5).tolist()} . k; "
         f"form on the non-receding hyperplane {np.round(hyp_form, 4).tolist()}; smallest |c+| in box 6: {best_k[0]}")

# (b) the centre: what differences hide and what a source's own root shows
ok_shift = True
for _ in range(50):
    w = np.concatenate([np.zeros(8, dtype=object), O([random.randint(-9, 9) for _ in range(4)])])
    S = [np.concatenate([O(R[random.randrange(240)]), O([random.randint(-4, 4) for _ in range(4)])]) for _ in range(6)]
    for t in (1, 5, 30, 77):
        d1 = [MT[t] @ s - MT[t] @ S[0] for s in S]; d2 = [MT[t] @ (s + w) - MT[t] @ (S[0] + w) for s in S]
        ok_shift &= all(bool((a_ == b_).all()) for a_, b_ in zip(d1, d2))
# own root: recover x(0) from the E8 parts a(0..4) alone.  a(t) = W a(t-1) + m_t theta, m_t = sum_{k != j} x_k(t-1)
THo = O(TH); LOOPo = O(LOOP); THROWo = O(THROW)
def recover(apath):
    m = []
    for t in range(1, 5):
        diff = apath[t] - WTo @ apath[t - 1]
        mt = int(diff[0]) // int(TH[0]); assert (diff == mt * THo).all(); m.append(mt)
    xs = sympy.symbols('x1:5'); x = list(xs); eqs = []
    for t in range(1, 5):
        j = (t - 1) % 4
        mt = sum(x[k] for k in range(4) if k != j); eqs.append(sympy.Eq(mt, m[t - 1]))
        gbit = int(THROWo @ (LOOPo @ apath[t - 1]))
        x[j] = x[j] + mt - gbit
    sol = sympy.solve(eqs, xs, dict=True)
    return [int(sol[0][s]) for s in xs] if len(sol) == 1 and len(sol[0]) == 4 else None
ok_rec = True
for _ in range(40):
    x0 = [random.randint(-9, 9) for _ in range(4)]
    v = np.concatenate([O(R[random.randrange(240)]), O(x0)])
    ap = [(MT[t] @ v)[:8] for t in range(5)]
    ok_rec &= recover(ap) == x0
ok_norm = all(int((MT[t] @ v)[:8] @ C8o @ (MT[t] @ v)[:8]) + int(qM([int(c) for c in (MT[t] @ v)[8:]])) == int(v @ G @ v) for t in range(0, 40))
Q5['b_centre'] = dict(all_differences_unchanged_when_every_source_is_moved_by_the_same_pixel_offset=bool(ok_shift),
                      own_pixel_recovered_from_own_E8_parts_of_ticks_0_to_4=bool(ok_rec),
                      relation="a(t) = W a(t-1) + m_t theta with m_t = sum_(k != j) x_k(t-1): the root on the pixel carries the pixel's distance from x = 0; also a.a = <v,v> - q(x)",
                      total_norm_kept=bool(ok_norm))
progress('Q5', '(b) centre', f"differences blind to a common pixel shift: {ok_shift}; own pixel read back from own E8 parts of ticks 0..4: {ok_rec}")

# (c) a ball of sources around A
ball = [k for k in itertools.product(range(-2, 3), repeat=4)]
D0 = np.zeros((len(ball), 12), dtype=object); D0[:, 8:] = O(ball)
shape = {}
def axes(X):
    X = X - X.mean(0); s = np.linalg.svd(X, compute_uv=False) / math.sqrt(len(X)); return s.tolist()
for t in (0, 1, 2, 3, 4, 8, 12, 16, 30, 60):
    D = D0 @ MT[t].T
    Df = np.array([[float(int(c)) for c in row] for row in D.tolist()])
    Dfix = Df @ np.linalg.matrix_power(Pf, (-t) % 4).T
    sp_t = Df[:, 8:] @ SPACE; sp_fix = Dfix[:, 8:] @ SPACE
    pl = Df[:, 8:] @ LAYOUTS[0].astype(float); plf = Dfix[:, 8:] @ LAYOUTS[0].astype(float)
    ax_s = axes(sp_t); ax_p = axes(pl); ax4 = axes(Df[:, 8:]); ax12 = axes(Df)
    # direction of the long axis in space against the growing line's space direction (turning frame: P^t)
    u_t = (np.linalg.matrix_power(Pf, t % 4) @ vpf)[8:] @ SPACE
    lead = np.linalg.svd(sp_t - sp_t.mean(0))[2][0]
    shape[str(t)] = dict(space_axes_rms=ax_s, plate_axes_rms=ax_p, link_space_axes_rms=ax4, all_12_axes_rms=ax12[:4],
                         T_rms=float(Df[:, 8:].sum(1).std()), long_axis_cosine_with_growing_line_space=float(abs(lead @ u_t) / np.linalg.norm(u_t)),
                         share_of_variance_on_long_axis_space=float(ax_s[0] ** 2 / max(sum(a * a for a in ax_s), 1e-300)),
                         sources_whose_E8_part_is_still_zero=int(sum(not any(row[:8]) for row in D.tolist())))
# mixed ball: random roots too
random.seed(11)
Dm = np.zeros((625, 12), dtype=object); Dm[:, 8:] = O(ball)
ra = R[0]
for n in range(625):
    Dm[n, :8] = O(R[random.randrange(240)] - ra)
shape_m = {}
for t in (0, 4, 8, 16, 30, 60):
    Df = np.array([[float(int(c)) for c in row] for row in (Dm @ MT[t].T).tolist()])
    shape_m[str(t)] = dict(space_axes_rms=axes(Df[:, 8:] @ SPACE), plate_axes_rms=axes(Df[:, 8:] @ LAYOUTS[0].astype(float)))
# with the growing part subtracted: the ball's bounded remainder
Rem = (np.eye(12) - Pplus) @ np.array([[float(int(c)) for c in row] for row in D0.tolist()]).T
rem_axes = {}
cur = Rem.copy()
for t in range(1, 61):
    cur = (np.eye(12) - Pplus) @ (Wf @ cur)
    if t in (4, 8, 16, 30, 60): rem_axes[str(t)] = axes((cur[8:].T) @ SPACE)
Q5['c_ball'] = dict(ball="625 sources, the same root, pixel offsets in {-2..2}^4 around A", shape_by_tick=shape, mixed_roots_ball=shape_m,
                    remainder_without_the_growing_part_space_axes=rem_axes)
progress('Q5', '(c) ball', "; ".join(f"t={t}: space axes {np.round(shape[str(t)]['space_axes_rms'], 2).tolist()}" for t in (0, 4, 8, 16, 30)))

# (d) a Hubble-type statement.  fixed frame (P^-t): D(t) = W^t d(0); velocity D(t+1) - D(t) against D(t)
hub = {}
for name in ('link n1', 'time (1,1,1,1)', 'x axis (1,1,-1,-1)', 'y axis (1,-1,1,-1)', 'z axis (1,-1,-1,1)', 'layout i dropped (1,0,1,0)'):
    d0 = np.concatenate([np.zeros(8, dtype=object), O(SEP[name])])
    rows = {}
    for t in (4, 8, 16, 30, 60, 120):
        a_ = np.array([float(int(c)) for c in (WP[t] @ d0)]); b_ = np.array([float(int(c)) for c in (WP[t + 1] @ d0)])
        along = float(lpf @ a_); vel_along = float(lpf @ (b_ - a_))
        tr_a = a_ - along * vpf; tr_v = (b_ - a_) - vel_along * vpf
        rows[str(t)] = dict(along=along, velocity_along=vel_along, ratio=vel_along / along, transverse_size_links=float(np.abs(tr_a[8:]).max()),
                            transverse_velocity_links=float(np.abs(tr_v[8:]).max()))
    hub[name] = rows
# turning frame: per four ticks and per 60 ticks the same frame returns: d(t+4) - d(t) -> (rho^4 - 1) d(t)
d0 = np.concatenate([np.zeros(8, dtype=object), O((1, 1, -1, -1))])
r4 = []
for t in (40, 80, 120):
    a_ = MT[t] @ d0; b_ = MT[t + 4] @ d0
    k = int(np.argmax([abs(int(c)) for c in a_[8:]])); r4.append(float(int(b_[8 + k] - a_[8 + k])) / float(int(a_[8 + k])))
Q5['d_hubble'] = dict(statement="along the line D(t) = c_+ rho^t: velocity D(t+1) - D(t) = (rho - 1) D(t) exactly; H = rho - 1 a tick (ln rho continuous); transverse: bounded, no trend",
                      fixed_frame_rows=hub, turning_frame_four_tick_ratio=r4, rho4_minus_1=float(rho**4 - 1),
                      per_day_factor=float(rho**30), per_day_note="P^30 = P^2 != 1: after a day the links 1,3 and 2,4 are swapped; the turning frame returns after 4 ticks, a day's frame after 60")
progress('Q5', '(d) Hubble', f"ratio velocity/position along the line at t=60: {[round(hub[n]['60']['ratio'], 9) for n in hub]} against rho-1 = {float(rho - 1):.9f}; four-tick ratio {r4} against {float(rho**4 - 1):.6f}")

# (e) frames
P_commutes = bool((P @ W12 == W12 @ P).all())
P_order = next(n for n in range(1, 9) if (np.linalg.matrix_power(Pf, n) == np.eye(12)).all())
# per-day map in the fixed frame W^30 and the turning frame P^30 W^30 = P^2 W^30
ev30 = np.linalg.eigvals(np.linalg.matrix_power(Wf, 30))
ang30 = sorted(set(round(abs(math.atan2(e.imag, e.real)) / (2 * math.pi), 6) for e in ev30 if abs(abs(e) - 1) < 1e-4))
ev4 = np.linalg.eigvals(np.linalg.matrix_power(Wf, 4))
ang4 = sorted(set(round(abs(math.atan2(e.imag, e.real)) / (2 * math.pi), 6) for e in ev4 if abs(abs(e) - 1) < 1e-6))
Q5['e_frames'] = dict(P_commutes_with_W12=P_commutes, P_order=P_order,
                      fixed_frame="s(t) = W_12^t s(0) = c_+ rho^t v_+ + c_- rho^-t v_- + R^t u: steady growth on one fixed line, the rest turning by five fixed angles",
                      turning_frame="s(t) = P^t W_12^t s(0): the same with the links relabelled every tick; the growing line visits P^t v_+ (four lines)",
                      unit_circle_angles_per_tick=angles, per_four_ticks=ang4, per_day=ang30,
                      period_of_bounded_part="quasi-periodic (no period): four irrational angles; only the A2 plane is periodic (3 ticks; 12 with the links' turn)",
                      return_miss_30_60_120=[miss(30), miss(60), miss(120)], best_returns_to_1e6=best)
progress('Q5', '(e) frames', f"P commutes with W12: {P_commutes}; angles per tick {angles}; per day {ang30}")
RES['Q5'] = Q5
RES['runtime_s'] = round(time.time() - T0, 1)
json.dump(J(RES), open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
progress('done', 'all', f"{RES['runtime_s']} s")

# ---------------------------------------------------------------- added after seeing the first output (no rule changed): the A2 plane, exactly
X = {}
P3o = O(P3s.tolist())                                 # exact rationals
Gs = sympy.Matrix(G.tolist())
def n3(v):
    w = P3s * sympy.Matrix([int(c) for c in v]); return (w.T * Gs * w)[0]
a2n = [n3(roots12[i]) for i in range(240)]
X['A2_plane_norm_of_each_root_at_x0_exact'] = {k: dict(Counter(str(a2n[i]) for i in groups[k])) for k in ('pure2', 'pure3', 'pure5', 'mixed')}
X['A2_plane_norm_by_counts_class'] = {k: dict(Counter(str(a2n[i]) for i in groups[k])) for k in groups if k.startswith('counts')}
# period-3 Fourier power of the bits against it
p3 = [sympy.Rational(int(sum((g[i][r::3].sum() - sympy.Rational(int(g[i].sum()), 3)) ** 2 for r in range(3))) if False else 0) for i in range(1)]
pw3 = []
for i in range(240):
    s = [sympy.Rational(int(g[i][r::3].sum())) for r in range(3)]; m = sum(s) / 3
    pw3.append(sum((c - m) ** 2 for c in s))
ratio = set(str(a2n[i] / pw3[i]) for i in range(240) if pw3[i] != 0)
X['A2_norm_over_period3_power_of_bits'] = sorted(ratio); X['A2_zero_iff_no_period3_part'] = all((a2n[i] == 0) == (pw3[i] == 0) for i in range(240))
# the pairs that never part
pairs = []
for p in plane:
    if p[0] == 6:
        e = p[5]
        for (ra, rb) in root_differences(e[:8]):
            d0 = O(list(e))
            per_turn = next(t for t in range(1, 61) if (MT[t] @ d0 == d0).all())
            per_fix = next(t for t in range(1, 61) if (WP[t] @ d0 == d0).all())
            ia, ib = INDEX[ra], INDEX[rb]
            pairs.append(dict(root_A=list(ra), root_B=list(rb), classes=[str(cls[ia]), str(cls[ib])], counts=[EQ[ia], EQ[ib]], product=int(PR[ia, ib]),
                              pixel_offset_B_minus_A=list(e[8:]), T=int(sum(e[8:])), space_times_2=[int(c) for c in O(list(e[8:])) @ O((SPACE * 2).astype(int))],
                              q=int(qM(list(e[8:]))), period_fixed_frame=per_fix, period_turning_frame=per_turn,
                              separation_path_links_turning={str(t): [int(c) for c in (MT[t] @ d0)[8:]] for t in range(0, 13)},
                              c_plus_A=float(cp0f[ia]), c_plus_B=float(cp0f[ib]), c_plus_of_pixel_offset=float(func @ np.array(e[8:], dtype=float))))
X['pairs_that_never_part'] = pairs
X['number_of_ordered_pairs'] = len(pairs)
# any two sources: the pair never parts iff their separation is in the plane; the smallest plane vectors and what else they could be
X['plane_shells'] = dict(Counter((p[0], p[1], p[2]) for p in plane if p[0] <= 54).items().__iter__() and {str(k): v for k, v in sorted(Counter((p[0], p[1], p[2]) for p in plane if p[0] <= 54).items())})
RES['extra'] = X
json.dump(J(RES), open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
progress('extra', 'A2 plane exact', f"A2 norm of the roots: {X['A2_plane_norm_of_each_root_at_x0_exact']}; ratio to the bits' period-3 power: {X['A2_norm_over_period3_power_of_bits']}; "
         f"pairs that never part: {len(pairs)} ordered, classes {Counter(str(p['classes']) for p in pairs)}, periods {set((p['period_fixed_frame'], p['period_turning_frame']) for p in pairs)}")
