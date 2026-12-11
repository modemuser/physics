"""run2142, ARM A: the FULL hop (CRY-1657; run 1946's arm (F)), every rule from the records.
One tick t -> t+1 in the frame that turns with the links (as run 2139), j = 1 + (t mod 4):
    a1 = L a (the eight reflections);  p = -<x, n_j> - <a1, theta> = sum_(k != j) x_k - <a1, theta>;
    a <- a1 + p theta;   x_j <- x_j + p.         (reflection in beta_j = -n_j - theta after the loop)
Exact integers (Python ints in object arrays)."""
from common import *
from fractions import Fraction
RES = {}
O = lambda M: np.array(M, dtype=object)


def Tmat(j):
    """12 x 12 integer matrix of one tick with the hop on link j (0..3), on (a, x)."""
    M = np.zeros((12, 12), dtype=object)
    M[:8, :8] = LOOP
    M[8:, 8:] = np.eye(4, dtype=np.int64)
    row = np.zeros(12, dtype=object)                 # p as a row vector
    row[:8] = -(THROW @ LOOP)
    for k in range(4):
        if k != j:
            row[8 + k] = 1
    H = np.zeros((12, 12), dtype=object)
    H[:8, :] = np.outer(TH, row)
    H[8 + j, :] = row
    return M + H


T = [Tmat(j) for j in range(4)]
I12 = np.eye(12, dtype=object)
# ---- A0: conventions against core's E12 and run 1946 (F)
toE12 = np.zeros((12, 12), dtype=object)             # (a, x) -> E12 simple-root coordinates
toE12[:8, :8] = np.eye(8, dtype=np.int64)
toE12[:, 8:] = LINKS.T
fromE12 = np.array([[Fraction(int(v)) for v in row] for row in toE12], dtype=object)
# invert exactly (integer, unimodular)
import sympy
fromE12 = O(sympy.Matrix(toE12.tolist()).inv().tolist())
assert all(int(v) == v for v in fromE12.flatten())
fromE12 = O([[int(v) for v in row] for row in fromE12.tolist()])


def refl12(beta):
    return I12 - np.outer(O(beta), O(beta) @ O(C12))


def simple(k):                                       # node k (1..12)
    e = np.zeros(12, dtype=object); e[k - 1] = 1
    return refl12(e)


c8_12 = I12
for k in (4, 2, 3, 5, 1, 6, 7, 8):                   # rightmost applied first: s8 s7 s6 s1 s5 s3 s2 s4
    c8_12 = simple(k) @ c8_12
ok_beta = ok_T = True
emb_th = np.concatenate([TH, np.zeros(4, dtype=np.int64)])
for j in range(4):
    beta = -LINKS[j] - emb_th
    ok_beta &= int(beta @ C12 @ beta) == 2
    Tcore = fromE12 @ (refl12(beta) @ c8_12) @ toE12
    ok_T &= bool((Tcore == T[j]).all())
hop_only = [fromE12 @ refl12(-LINKS[j] - emb_th) @ toE12 for j in range(4)]
ok_inv = all((h @ h == I12).all() for h in hop_only)
G12 = toE12.T @ O(C12) @ toE12                       # Gram on (a, x): diag(E8, 1 - J)
ok_gram = bool((G12[:8, :8] == C8).all() and (G12[8:, 8:] == (np.ones((4, 4), dtype=int) - 2 * np.eye(4, dtype=int)) + np.eye(4, dtype=int) - np.ones((4,4),dtype=int) + (np.ones((4,4),dtype=int) - np.eye(4,dtype=int)) * -1 + np.eye(4, dtype=int) * 0).all()) if False else \
    bool((G12[:8, :8] == C8).all() and (G12[:8, 8:] == 0).all() and all(G12[8 + i, 8 + k] == (0 if i == k else -1) for i in range(4) for k in range(4)))
ok_iso = all((T[j].T @ G12 @ T[j] == G12).all() for j in range(4))
# E12's Coxeter turn and the links' turn
W12 = fromE12 @ (simple(12) @ simple(11) @ simple(10) @ simple(9) @ c8_12) @ toE12
Pturn = fromE12 @ (simple(10) @ simple(11) @ simple(12)) @ toE12
perm = [int(np.nonzero(Pturn[8:, 8 + k])[0][0]) for k in range(4)]
ok_node9 = bool((hop_only[0] == fromE12 @ simple(9) @ toE12).all())
ok_W12 = bool((W12 == np.linalg.matrix_power(Pturn, 3) @ T[0]).all())        # W12 = P^-1 T_1
prodT = I12
ok_frame = True
Wp = I12; Pp = I12
for t in range(1, 41):
    prodT = T[(t - 1) % 4] @ prodT
    Wp = W12 @ Wp; Pp = Pturn @ Pp
    ok_frame &= bool((prodT == Pp @ Wp).all())
ok_four = bool((T[3] @ T[2] @ T[1] @ T[0] == W12 @ W12 @ W12 @ W12).all())
# run 1946 (F) (fixed frame: hop on slot 0 with m = c1+c2+c3, then the content turns)
def run1946_F(r, nt):
    a, c = [int(v) for v in r], (0, 0, 0, 0)
    cs = [c]
    for t in range(nt):
        a1 = [int(v) for v in LOOP @ np.array(a, dtype=object)]
        g = int(sum(int(THROW[k]) * a1[k] for k in range(8)))
        p = c[1] + c[2] + c[3] - g
        a = [a1[k] + p * int(TH[k]) for k in range(8)]
        c = (c[1], c[2], c[3], c[0] + p)
        cs.append(c)
    return cs
ok46 = True
for i in range(0, 240, 7):
    cs = run1946_F(R[i], 60)
    v = np.concatenate([O(R[i]), np.zeros(4, dtype=object)])
    for t in range(61):
        if tuple(cs[t]) != tuple(int(v[8 + (k + t) % 4]) for k in range(4)):
            ok46 = False
        v = T[t % 4] @ v
RES['A0'] = dict(beta_norm_2=bool(ok_beta), tick_matrix_equals_core_reflection_after_c8=bool(ok_T), gram_is_E8_plus_1_minus_J=ok_gram,
                 isometry=bool(ok_iso), hop_is_node9_for_link1=ok_node9, links_turn_P_s10s11s12_sends_link_k_to=[p + 1 for p in perm],
                 W12_equals_Pinv_T1=ok_W12, product_of_t_ticks_equals_P_t_W12_t_for_t_to_40=bool(ok_frame),
                 four_ticks_equal_W12_fourth_power=ok_four, matches_run1946_F_35_roots_60_ticks=ok46,
                 W12="s12 s11 s10 s9 s8 s7 s6 s1 s5 s3 s2 s4 (rightmost first)")
progress('A', 'A0 conventions', f"T_j = s_beta_j c8 on core's E12: {ok_T}; isometry {ok_iso}; W12 = P^-1 T_1: {ok_W12}; "
         f"t ticks = P^t W12^t (t<=40): {ok_frame}; 4 ticks = W12^4: {ok_four}; run 1946 (F): {ok46}")
# ---- A1: reversible
detT = [int(sympy.Matrix(T[j].tolist()).det()) for j in range(4)]
Tinv = [O(sympy.Matrix(T[j].tolist()).inv().tolist()) for j in range(4)]
RES['A1'] = dict(hop_reflection_twice_identity_each_link=bool(ok_inv), det_of_tick=detT,
                 inverse_integer=all(all(int(v) == v for v in Ti.flatten()) for Ti in Tinv),
                 inverse="a1 = a' - p theta, x_j = x'_j - p with p = -<x', n_j> - <a', theta> ... i.e. undo the hop (the same reflection), then L^-1")
# check inverse formula: hop then hop
progress('A', 'A1 reversible', f"each hop twice = identity: {ok_inv}; det of the tick {detT}; inverse is an integer matrix")

# ---- A2: point source, all 240 roots at x = 0
NT = 240
V = np.zeros((NT + 1, 240, 12), dtype=object)
V[0, :, :8] = R
for t in range(NT):
    V[t + 1] = V[t] @ T[t % 4].T
qx = lambda x: (x ** 2).sum(-1) - x.sum(-1) ** 2
aa = np.array([[int(V[t, i, :8] @ O(C8) @ V[t, i, :8]) for i in range(240)] for t in range(NT + 1)], dtype=object)
qq = qx(V[:, :, 8:])
tot_ok = bool((aa + qq == 2).all())
isroot = (aa == 2)
nroot = isroot.sum(1)
first_leave = np.array([next((t for t in range(NT + 1) if not isroot[t, i]), NT + 1) for i in range(240)])
last_root = np.array([max(t for t in range(NT + 1) if isroot[t, i]) for i in range(240)])
first_move = np.array([next((t for t in range(NT + 1) if any(V[t, i, 8:] != 0)), NT + 1) for i in range(240)])
from collections import Counter
import math
xmax = [max(max(abs(int(v)) for v in V[t, i, 8:]) for i in range(240)) for t in range(NT + 1)]
xmed = [sorted(max(abs(int(v)) for v in V[t, i, 8:]) for i in range(240))[120] for t in range(NT + 1)]
rate = lambda s, t0, t1: math.exp((math.log(s[t1]) - math.log(s[t0])) / (t1 - t0))
# reversibility on the cloud
back = V[NT].copy()
for t in range(NT - 1, -1, -1):
    back = back @ Tinv[t % 4].T
rev_ok = bool((back == V[0]).all())
RES['A2'] = dict(total_norm_2_kept_all_ticks=tot_ok, run_back_240_ticks_returns_start=rev_ok,
                 roots_whose_E8_part_is_a_root_at_tick={str(t): int(nroot[t]) for t in list(range(0, 41)) + [60, 120, 240]},
                 first_tick_E8_part_not_a_root_histogram={str(k): v for k, v in sorted(Counter(first_leave.tolist()).items())},
                 last_tick_E8_part_is_a_root_histogram={str(k): v for k, v in sorted(Counter(last_root.tolist()).items())},
                 first_tick_moved_histogram={str(k): v for k, v in sorted(Counter(first_move.tolist()).items())},
                 a_norm_max={str(t): str(max(aa[t])) for t in (1, 2, 4, 8, 16, 30, 60, 120, 240)},
                 a_norm_min={str(t): str(min(aa[t])) for t in (1, 2, 4, 8, 16, 30, 60, 120, 240)},
                 x_maxabs={str(t): str(xmax[t]) for t in (1, 2, 4, 8, 16, 30, 60, 120, 240)},
                 growth_per_tick_max=dict(t40_80=rate(xmax, 40, 80), t80_160=rate(xmax, 80, 160), t160_240=rate(xmax, 160, 240)),
                 growth_per_tick_median=dict(t80_160=rate(xmed, 80, 160), t160_240=rate(xmed, 160, 240)),
                 rho12=1.2612309611371388)
progress('A', 'A2 point source', f"a.a + q(x) = 2 kept: {tot_ok}; back 240 ticks: {rev_ok}; E8 parts still roots at t=1,2,4,8,16,30,40: "
         f"{[int(nroot[t]) for t in (1, 2, 4, 8, 16, 30, 40)]}; last tick a root (max) {int(last_root.max())}; "
         f"growth a tick (max |x|, ticks 160..240) {rate(xmax, 160, 240):.6f} against 1.261231")

# ---- eigen-analysis of W12 (floats, digits): the growing line
W12f = np.array(W12.tolist(), dtype=float)
ev, evec = np.linalg.eig(W12f)
k = int(np.argmax(np.abs(ev)))
lam = ev[k].real
vplus = evec[:, k].real
evl, evecl = np.linalg.eig(W12f.T)
kl = int(np.argmin(np.abs(evl - lam)))
lplus = evecl[:, kl].real
lplus = lplus / (lplus @ vplus)
cplus = vplus[8:] / vplus[8]                          # link content of the growing line, fixed frame
alpha = R @ lplus[:8]                                 # amplitude of each root on the growing line
mods = sorted(np.round(np.abs(ev), 6).tolist())
on_circle = int(sum(abs(abs(e) - 1) < 1e-9 for e in ev))
# in the turning frame the content at tick t is P^t (lam^t alpha c+): link content
Pf = np.array(Pturn.tolist(), dtype=float)[8:, 8:]
content = [np.linalg.matrix_power(Pf, t) @ cplus * lam ** t for t in range(8)]
SPACE = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
def split(c, lay):
    """lattice time T, space (x, y, z), plate (2) of a link content c."""
    return float(c.sum()), (c @ SPACE).tolist(), (c @ LAYOUTS[lay]).tolist()
grow = {}
for li, ln in enumerate(LAYNAMES):
    rows = []
    for t in range(8):
        Tt, sp, pl = split(content[t] / lam ** t, li)
        rows.append(dict(t_mod_4=t % 4, link_content=[round(float(v), 6) for v in content[t] / lam ** t], T=round(Tt, 6),
                         space_xyz=[round(v, 6) for v in sp], plate=[round(v, 6) for v in pl]))
    grow[ln] = rows[:4]
RES['A_eigen'] = dict(lambda_plus=lam, moduli_of_eigenvalues=mods, eigenvalues_on_unit_circle=on_circle,
                      growing_line_link_content_fixed_frame=[float(v) for v in cplus],
                      is_1_rho_rho2_rho3=bool(np.allclose(sorted(np.abs(cplus)), [1, lam, lam ** 2, lam ** 3], atol=1e-6)),
                      amplitude_alpha_min_abs=float(np.abs(alpha).min()), amplitude_positive=int((alpha > 0).sum()),
                      amplitude_negative=int((alpha < 0).sum()),
                      growing_line_in_turning_frame_per_layout=grow,
                      speed_of_line=float(np.linalg.norm(cplus @ SPACE) / abs(cplus.sum())))
progress('A', 'eigen', f"lambda+ = {lam:.10f}; eigenvalues on the unit circle: {on_circle} of 12; growing line's link content (fixed frame) "
         f"{np.round(cplus, 4).tolist()}; amplitudes: {int((alpha > 0).sum())} forward, {int((alpha < 0).sum())} backward, min |alpha| {np.abs(alpha).min():.4f}")

# ---- A3: sources differing only in the dropped coordinates
KER = {'i': [(1, 0, 1, 0), (0, 1, 0, 1)], 'ii': [(1, 1, 0, 0), (0, 0, 1, 1)], 'iii': [(1, 0, 0, 1), (0, 1, 1, 0)]}
MT = [I12]
for t in range(NT):
    MT.append(T[t % 4] @ MT[-1])
A3 = {}
for li, ln in enumerate(LAYNAMES):
    pi = O(LAYOUTS[li])                                # (4, 2)
    k1, k2 = [O(k) for k in KER[ln]]
    assert not (k1 @ pi).any() and not (k2 @ pi).any()
    # response matrices: plate difference at tick t = B_t (m1, m2)^T for offset m1 k1 + m2 k2
    Bt = []
    for t in range(NT + 1):
        cols = []
        for kk in (k1, k2):
            v = MT[t] @ np.concatenate([np.zeros(8, dtype=object), kk])
            cols.append(v[8:] @ pi)
        Bt.append(np.array(cols, dtype=object).T)      # 2 x 2
    first_diff = next(t for t in range(NT + 1) if Bt[t].any())
    det = [int(Bt[t][0, 0] * Bt[t][1, 1] - Bt[t][0, 1] * Bt[t][1, 0]) for t in range(NT + 1)]
    first_inv = next(t for t in range(NT + 1) if det[t] != 0)
    first_unimod = next((t for t in range(NT + 1) if abs(det[t]) == 1), None)
    # rank of the stacked map over ticks 1..n
    def rank_upto(n):
        return sympy.Matrix([[int(v) for v in row] for t in range(1, n + 1) for row in Bt[t].tolist()]).rank()
    first_rank2 = next(n for n in range(1, 20) if rank_upto(n) == 2)
    # the E8 part: the root on the pixel differs too
    e8diff = []
    for t in range(1, 9):
        e8diff.append([[int(v) for v in (MT[t] @ np.concatenate([np.zeros(8, dtype=object), kk]))[:8]] for kk in (k1, k2)])
    # explicit test with real sources: all 240 roots, offsets m in a small box
    ok_lin = True; n_tested = 0; distinct = True
    offs = [(m1, m2) for m1 in range(-3, 4) for m2 in range(-3, 4)]
    for i in range(0, 240, 16):
        base = np.concatenate([O(R[i]), np.zeros(4, dtype=object)])
        pics = {}
        for (m1, m2) in offs:
            v = base.copy(); v[8:] = m1 * k1 + m2 * k2
            path = []
            for t in range(1, 13):
                w = MT[t] @ v
                w0 = MT[t] @ base
                d = (w[8:] - w0[8:]) @ pi
                ok_lin &= bool((d == Bt[t] @ O([m1, m2])).all())
                path.append(tuple(int(z) for z in (w[8:] @ pi)))
            pics[(m1, m2)] = tuple(path)
            n_tested += 1
        distinct &= len(set(pics.values())) == len(offs)
    A3[ln] = dict(kernel_basis=KER[ln], dropped="lattice time T and space axis " + {'i': 'y', 'ii': 'x', 'iii': 'z'}[ln],
                  first_tick_plate_paths_differ=first_diff, first_n_with_stacked_rank_2=first_rank2,
                  first_tick_single_plate_position_gives_offset=first_inv, det_Bt_first_12=det[1:13],
                  first_tick_det_pm1=first_unimod,
                  B_t_first_8={str(t): [[int(v) for v in row] for row in Bt[t].tolist()] for t in range(1, 9)},
                  E8_part_of_the_difference_first_8_ticks=e8diff,
                  linear_formula_checked_on_sources=bool(ok_lin), sources_tested=n_tested,
                  all_49_offsets_give_distinct_plate_paths_12_ticks=bool(distinct),
                  growth_of_difference=rate([max(abs(int(v)) for v in Bt[t].flatten()) or 1 for t in range(NT + 1)], 160, 240))
RES['A3'] = A3
# translation: the plate has a centre
v = MT[1] @ np.concatenate([np.zeros(8, dtype=object), O([0, 1, 0, 0])])
RES['A3_centre'] = dict(note="the hop's mirrors pass through x = 0: a shift of the source by any x0 changes the path by M_t (0, x0), not by x0",
                        M_1_of_0_n2=[int(z) for z in v], T_j_n_k="n_k + n_j + theta (k != j), n_j fixed (CRY-1057)")
progress('A', 'A3 dropped coordinates', '; '.join(f"layout ({ln}): differ from tick {A3[ln]['first_tick_plate_paths_differ']}, offset read from ticks 1..{A3[ln]['first_n_with_stacked_rank_2']}, "
         f"from one position at tick {A3[ln]['first_tick_single_plate_position_gives_offset']}, 49 offsets distinct: {A3[ln]['all_49_offsets_give_distinct_plate_paths_12_ticks']}" for ln in LAYNAMES))

# ---- A4: plate paths of each root over 240 ticks
X = V[:, :, 8:]                                        # (241, 240, 4) link coordinates, turning frame
A4 = {}
Xf = np.array([[[float(v) for v in X[t, i]] for i in range(240)] for t in range(NT + 1)])
# periodicity: does any root return to (root, x = 0)?  does any plate path return to its pixel with period?
returns = int(sum(1 for i in range(240) for t in range(1, NT + 1) if (V[t, i] == V[0, i]).all()))
for li, ln in enumerate(LAYNAMES):
    pl = Xf @ LAYOUTS[li]                              # (241, 240, 2)
    plate_exact = X @ O(LAYOUTS[li])
    back_at_pixel = [int(sum(1 for i in range(240) if not plate_exact[t, i].any())) for t in (30, 60, 120, 240)]
    Tt = Xf.sum(-1)
    sp = Xf @ SPACE
    dropped_axis = {'i': 1, 'ii': 0, 'iii': 2}[ln]
    # shares at late ticks: |plate| against |T| and |dropped space|
    late = {}
    for t in (60, 61, 62, 63, 120, 121, 122, 123, 236, 237, 238, 239, 240):
        late[str(t)] = dict(median_abs_plate_over_abs_T=float(np.median(np.linalg.norm(pl[t], axis=1) / np.abs(Tt[t]))),
                            median_abs_dropped_space_over_abs_T=float(np.median(np.abs(sp[t][:, dropped_axis]) / np.abs(Tt[t]))),
                            plate_direction_of_root_0=[float(x) for x in (pl[t, 0] / np.linalg.norm(pl[t, 0]))])
    # step on the plate each tick: only link j moves, so the step is along d_j: sizes
    step = np.diff(pl, axis=0)                         # (240, 240, 2)
    along = [bool(np.allclose(step[t] - np.outer(step[t] @ LAYOUTS[li][t % 4], LAYOUTS[li][t % 4]), 0)) for t in range(NT)]
    signs = [[int(np.sign(step[t, i] @ LAYOUTS[li][t % 4])) for t in range(200, 240)] for i in (0, 100)]
    # the part left after the growing line is taken off (digits): bounded?
    resid = Xf.copy()
    for t in range(0, 61):
        resid[t] = Xf[t] - np.outer(alpha * lam ** t, np.linalg.matrix_power(Pf, t) @ (vplus[8:]))
    resid_pl = resid[:61] @ LAYOUTS[li]
    A4[ln] = dict(roots_back_at_start_pixel_at_t_30_60_120_240=back_at_pixel,
                  every_step_is_along_the_ticks_link_direction=bool(all(along)),
                  late_shares=late,
                  sign_of_step_along_d_j_ticks_200_to_239_roots_0_and_100=signs,
                  bounded_part_on_plate_max_L1_ticks_0_to_60=float(np.abs(resid_pl).sum(-1).max()),
                  bounded_part_on_plate_max_L1_by_tick={str(t): float(np.abs(resid_pl[t]).sum(-1).max()) for t in (0, 10, 20, 30, 40, 50, 60)})
RES['A4'] = dict(states_returning_to_start_in_240_ticks=returns, per_layout=A4,
                 note="after the growing line is subtracted (float digits, ticks 0..60) what is left has 8 unit-circle eigenvalues "
                      "(Salem conjugates, not roots of unity), 2 cube roots of unity and the decaying 1/lambda")
# Salem conjugates: are the unit-circle eigenvalues roots of unity of small order?
ang = sorted(set(np.round(np.abs(np.angle(ev[np.abs(np.abs(ev) - 1) < 1e-9])) / (2 * np.pi), 8).tolist()))
RES['A4']['unit_circle_angles_in_turns'] = ang
progress('A', 'A4 paths', f"states back at start within 240 ticks: {returns}; layout (i): roots back at their pixel at t=30,60,120,240: "
         f"{A4['i']['roots_back_at_start_pixel_at_t_30_60_120_240']}; |plate|/|T| at t=240 (median): " +
         ', '.join(f"({ln}) {A4[ln]['late_shares']['240']['median_abs_plate_over_abs_T']:.4f}" for ln in LAYNAMES))
np.savez_compressed(os.path.join(HERE, 'full_hop_paths_t0_60.npz'), X=np.array(X[:61].tolist(), dtype=np.int64),
                    roots=R, layouts=LAYOUTS)
save('A', RES)
progress('A', 'done', 'arm A finished')
