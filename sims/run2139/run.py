"""run2139: the plate, phase 1 (notes/PLATE-PLAN.md).  Exact integers throughout.

(H)  THE HOP.  One tick at every pixel: a chronon with root a at x goes to root W a at x + g(a) n_j,
     g(a) = <W a, theta>, j = 1 + (t mod 4)   (CRY-1057: T_j a = W a + g(a) n_j; CRY-1657: node 9's reflection;
     CRY-1572, run 1946 (S): "loop, hop, then the links turn", here written in the frame that turns with the links).
     On M: x in Z^4 (coefficients on n_1..n_4).  On the plate: x in Z^2 = pi(Z^4), pi a put-in of this run (3 layouts).
(X2) THE REFLECTION MEETING (CRY-1805, run 2133): one root a pixel, a -> s_b(a), b -> s_a(b) if <a,b> = +-1.
"""
import sys, os, json, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from math import gcd
from collections import Counter
from physics import e8, tick, spacetime

T0 = time.time()
RES = {}
PROG = {'started': time.strftime('%H:%M:%S'), 'stages': []}


def progress(stage, info):
    PROG['stages'].append({'stage': stage, 'secs': round(time.time() - T0, 1), 'info': info})
    json.dump(PROG, open(os.path.join(HERE, 'progress.json'), 'w'), indent=1)
    rows = ''.join(f"<tr><td>{s['secs']}</td><td>{s['stage']}</td><td>{s['info']}</td></tr>" for s in PROG['stages'])
    done = PROG.get('done', False)
    html = (f"<!doctype html><meta charset='utf-8'>{'' if done else '<meta http-equiv=refresh content=2>'}"
            "<title>run2139: the plate, phase 1</title><style>body{font:14px system-ui;margin:2em}td{padding:2px 10px;"
            "border-bottom:1px solid #ddd;vertical-align:top}</style>"
            f"<h2>run2139: the plate, phase 1 ({'finished' if done else 'running'})</h2>"
            f"<p>started {PROG['started']}; {round(time.time() - T0, 1)} s so far. Hop (H) on M and on the plate, three layouts; "
            "reflection meeting (X2) on fixed links. Details: lab_notes.md, results.json.</p>"
            f"<table><tr><th>s</th><th>stage</th><th>result</th></tr>{rows}</table>")
    open(os.path.join(HERE, 'dashboard.html'), 'w').write(html)
    print(f"[{s_(time.time() - T0)}] {stage}: {info}", flush=True)


def s_(x):
    return f"{x:6.1f}s"


# ------------------------------------------------------------------------------------------------ E8 tables
R = np.array(e8.ROOTS, dtype=np.int64)
C = e8.CARTAN
P = R @ C @ R.T                                           # products <a, b>
INDEX = e8.INDEX
W = tick.tick_matrix()
THROW = np.array(e8.THETA, dtype=np.int64) @ C            # <., theta>
WPERM = np.array([INDEX[tuple(int(v) for v in W @ R[i])] for i in range(240)])
WINV = np.argsort(WPERM)
G0 = R @ THROW                                            # <a, theta>
G1 = G0[WPERM]                                            # g(a) = <W a, theta>: the hop of the tick that takes a to W a
NEG = np.array([INDEX[tuple(-v for v in r)] for r in e8.ROOTS])
STH = np.array([INDEX[tuple(int(v) for v in R[i] - G0[i] * np.array(e8.THETA))] for i in range(240)])   # s_theta a
RINGS = tick.rings()
RING_OF = np.zeros(240, dtype=np.int64)
for k, ring in enumerate(RINGS):
    for r in ring:
        RING_OF[INDEX[r]] = k
assert sorted(Counter(G1.tolist()).items()) == [(-2, 1), (-1, 56), (0, 126), (1, 56), (2, 1)]
BITS = np.array([tick.bits(r) for r in e8.ROOTS], dtype=np.int64)       # BITS[i, s] = <W^s a_i, theta>, s = 0..29
assert (BITS[:, 1] == G1).all()
NT = 240
WPOW = np.zeros((NT + 1, 240), dtype=np.int64)            # WPOW[t, i] = index of W^t a_i
WPOW[0] = np.arange(240)
for t in range(NT):
    WPOW[t + 1] = WPERM[WPOW[t]]
assert (WPOW[30] == WPOW[0]).all()
GT = np.array([[BITS[i, t % 30] for t in range(NT + 1)] for i in range(240)])    # g_t for t = 0..240
assert all((G0[WPOW[t]] == GT[:, t]).all() for t in range(NT + 1))

# space parts of the four links (CRY-532; the same as run 1946's space_xyz): even number of minus signs
SPACE = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=np.int64)     # 2 s_i
LAYOUTS = {'i': np.array([[1, 0], [0, 1], [-1, 0], [0, -1]]),
           'ii': np.array([[1, 0], [-1, 0], [0, 1], [0, -1]]),
           'iii': np.array([[1, 0], [0, 1], [0, -1], [-1, 0]])}

# ------------------------------------------------------------------------------------------------ H0: conventions
# (1) run 1946's (S) code (play_c_map.py, run(r, full=False)) in the FIXED frame: loop, hop along link 1, links turn
Lmat = e8.word((4, 2, 3, 5, 1, 6, 7, 8))
TH = np.array(e8.THETA, dtype=np.int64)


def run1946_S(r, nt):
    a, c = np.array(r, dtype=np.int64), (0, 0, 0, 0)
    cs = [c]
    for t in range(nt):
        a1 = Lmat @ a
        g = int(THROW @ a1)
        p = -g
        a = a1 + p * TH
        c = (c[1], c[2], c[3], c[0] + p)
        cs.append(c)
    return cs


# D[i, t] in Z^4: displacement in the frame turning with the links: hop g_(t+1) along link 1 + (t mod 4)
D = np.zeros((240, NT + 1, 4), dtype=np.int64)
for t in range(NT):
    D[:, t + 1] = D[:, t]
    D[:, t + 1, t % 4] += GT[:, t + 1]
ok = True
for i in range(240):
    cs = run1946_S(e8.ROOTS[i], 120)
    for t in range(121):
        # fixed-frame content c_t = turn^t applied to the co-turning one: slot k of c_t holds link (k + t) mod 4
        if tuple(cs[t]) != tuple(int(D[i, t, (k + t) % 4]) for k in range(4)):
            ok = False
RES['H0_matches_run1946_S'] = ok
# (2) CRY-1057 on E12 with core's coordinates: T_j = s_(beta_j) c8, beta_j = -n_j - theta
C12 = np.array(spacetime.cartan(12), dtype=np.int64)
LINKS = np.array(spacetime.null_links(12), dtype=np.int64)
Gl = LINKS @ C12 @ LINKS.T
assert all(Gl[i, j] == (0 if i == j else -1) for i in range(4) for j in range(4))
emb = lambda a: np.concatenate([np.asarray(a, dtype=np.int64), np.zeros(4, dtype=np.int64)])
refl12 = lambda v, b: v - int(v @ C12 @ b) * b
ok57 = True
for j in range(4):
    beta = -LINKS[j] - emb(TH)
    assert int(beta @ C12 @ beta) == 2
    for i in range(240):
        v = emb(Lmat @ R[i])
        out = refl12(v, beta)
        want = emb(R[WPERM[i]]) + G1[i] * LINKS[j]
        if not (out == want).all():
            ok57 = False
RES['H0_CRY1057_T_j_on_240_roots_x_4_links'] = ok57
# (3) CRY-1657: node 9's reflection on (a, x): (a + p theta, x + p n_1), p = <x, delta> - <a, theta>; twice = identity
rng = np.random.default_rng(0)
a9 = np.zeros(12, dtype=np.int64); a9[8] = 1
DELTA = np.array(spacetime.delta(12), dtype=np.int64)
ok1657 = ok_twice = True
for _ in range(2000):
    a = rng.integers(-5, 6, size=8); x = rng.integers(-5, 6, size=4)
    v = emb(a) + x @ LINKS
    out = refl12(v, a9)
    p = int((x @ LINKS) @ C12 @ DELTA) - int(THROW @ a)
    xw = x.copy(); xw[0] += p
    if not (out == emb(a + p * TH) + xw @ LINKS).all():
        ok1657 = False
    if not (refl12(out, a9) == v).all():
        ok_twice = False
RES['H0_CRY1657_formula_2000_random_vectors'] = ok1657
RES['Hb_hop_reflection_twice_is_identity_on_E12'] = ok_twice
# the plate's hop event (dots only: the pixel does not act back): (x, a) -> (x - <a,theta> n_j, s_theta a); twice = identity
RES['Hb_plate_hop_event_twice_identity'] = bool((STH[STH] == np.arange(240)).all() and (G0 + G0[STH] == 0).all())
progress('H0 conventions', f"matches run 1946 (S) on 240 roots x 120 ticks: {ok}; CRY-1057 T_j: {ok57}; CRY-1657 formula: {ok1657}; "
         f"node 9 twice = identity: {ok_twice}")

# ------------------------------------------------------------------------------------------------ H(c): T and M_e
Tm = np.zeros((240, 240), dtype=np.int8)       # g = 0: stays
Mm = {s: np.zeros((240, 240), dtype=np.int8) for s in (-2, -1, 1, 2)}   # Mm[s][W a, a] = 1 if g(a) = s
for i in range(240):
    (Tm if G1[i] == 0 else Mm[int(G1[i])])[WPERM[i], i] = 1
tot = Tm.astype(int) + sum(m.astype(int) for m in Mm.values())
assert (tot.sum(0) == 1).all() and (tot.sum(1) == 1).all()            # together: the permutation W
two = [i for i in range(240) if abs(G1[i]) == 2]
ring_theta = sorted(set(int(RING_OF[i]) for i in two))
ever_two = [i for i in range(240) if (np.abs(BITS[i]) == 2).any()]
RES['Hc'] = dict(
    form="psi_(t+1)(x) = T psi_t(x) + M_(+1) psi_t(x - d_j) + M_(-1) psi_t(x + d_j) + M_(+2) psi_t(x - 2 d_j) + M_(-2) psi_t(x + 2 d_j), "
         "d_j = pi(n_j), j = 1 + (t mod 4); matrices the same at every tick, only the direction d_j turns",
    nonzeros=dict(T=int(Tm.sum()), M_plus1=int(Mm[1].sum()), M_minus1=int(Mm[-1].sum()), M_plus2=int(Mm[2].sum()), M_minus2=int(Mm[-2].sum())),
    nearest_neighbour_only=False,
    roots_that_break_it_this_tick=[dict(index=i, root=list(map(int, R[i])), g=int(G1[i]), W_root=list(map(int, R[WPERM[i]]))) for i in two],
    rings_of_those=[dict(ring=k, length=len(RINGS[k])) for k in ring_theta],
    roots_with_a_bit_of_size_two_some_tick_of_the_day=len(ever_two),
    ticks_of_day_with_a_double_hop_somewhere=sorted(set(int(s) for i in ever_two for s in np.nonzero(np.abs(BITS[i]) == 2)[0])))
progress('H(c) matrices', f"T {int(Tm.sum())} ones, M+1 {int(Mm[1].sum())}, M-1 {int(Mm[-1].sum())}, M+2 {int(Mm[2].sum())}, M-2 {int(Mm[-2].sum())}; "
         f"roots with a double hop some tick of the day: {len(ever_two)}")

# ------------------------------------------------------------------------------------------------ H(d): displacements
A = BITS[:, 1::2].sum(1)        # odd s  -> links 1, 3
B = BITS[:, 0::2].sum(1)        # even s -> links 2, 4
F = BITS.sum(1)
assert (F == np.array([tick.day_sum(r) for r in e8.ROOTS])).all()
pred60 = np.stack([A, B, A, B], axis=1)
held60 = bool((D[:, 60] == pred60).all())
held120 = bool((D[:, 120] == 2 * pred60).all() and (D[:, 240] == 4 * pred60).all())
uniform = bool(all((D[:, t + 60] - D[:, t] == pred60).all() for t in range(0, 181)))
AmB = A - B
hist = sorted(Counter(AmB.tolist()).items())
ring_abs = {}
for i in range(240):
    ring_abs.setdefault(int(RING_OF[i]), set()).add(abs(int(AmB[i])))
flips = bool((AmB[WPERM] == -AmB).all())
# kinds in M per 60 ticks: interval <D, D> = sum c^2 - (sum c)^2 = 2 (A - B)^2 ... computed exactly
q60 = (pred60 ** 2).sum(1) - pred60.sum(1) ** 2
kinds = Counter('zero' if not pred60[i].any() else 'time-like' if q60[i] < 0 else 'null' if q60[i] == 0 else 'space-like' for i in range(240))
RES['Hd_M'] = dict(
    D60_is_A_n1n3_plus_B_n2n4=held60, D120_twice_D240_four_times=held120, same_every_60_ticks_from_any_start=uniform,
    note="A = sum of g_s over ODD s (s = 1, 3, .., 29), B = over EVEN s, g_s = <W^s a, theta> (core's bits); A + B = f",
    A_minus_B_histogram={str(k): v for k, v in hist}, nonzero=int((AmB != 0).sum()), zero=int((AmB == 0).sum()),
    W_flips_sign_of_A_minus_B=flips,
    abs_A_minus_B_by_ring={str(k): sorted(v) for k, v in sorted(ring_abs.items())},
    ring_lengths=[len(r) for r in RINGS],
    day_sum_histogram={str(k): v for k, v in sorted(Counter(F.tolist()).items())},
    AB_pairs_histogram={f"{a},{b}": v for (a, b), v in sorted(Counter(zip(A.tolist(), B.tolist())).items())},
    interval_of_D60="<D60, D60> = 2A^2 + 2B^2 - 4(A + B)^2 = (A - B)^2 - 3(A + B)^2",
    kinds_of_D60=dict(kinds),
    max_abs_link_coordinate_over_240_ticks=int(np.abs(D).max()),
    space_time_of_D60="T = 2(A + B) = 2f (sum of link coordinates); space part = (A - B)(0, 1, 0) with s_1..s_4 = (1/2)(+++), (+--), (-+-), (--+)")
sp60 = pred60 @ SPACE            # twice the space part
RES['Hd_M']['space_part_of_D60_is_(A-B)_along_y'] = bool((sp60[:, 1] == 2 * (A - B)).all() and (sp60[:, [0, 2]] == 0).all())
# the alternating sum of the bits is a product with one root: sum_s (-1)^s W^(-s) theta = 15 u_2, u_2 = (1,2,2,3,2,2,1,1) (CRY-1635: W u_2 = -u_2)
Winv_m = e8.word(tuple(reversed(tick.STANDARD_ORDER)))
assert (Winv_m @ W == np.eye(8, dtype=np.int64)).all()
cvec = np.zeros(8, dtype=np.int64); xv = TH.copy()
for s in range(30):
    cvec += (-1) ** s * xv
    xv = Winv_m @ xv
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
RES['Hd_M']['alternating_sum_vector'] = cvec.tolist()
RES['Hd_M']['A_minus_B_is_minus_15_times_product_with_u2'] = bool((cvec == 15 * U2).all() and (W @ U2 == -U2).all() and (A - B == -15 * (R @ C @ U2)).all())
RES['Hd_M']['product_u2_theta'] = int(U2 @ C @ TH)
progress('H(d) on M', f"D60 = A(n1+n3) + B(n2+n4): {held60}; A - B: {hist}; nonzero {int((AmB != 0).sum())} of 240; kinds {dict(kinds)}")

PL = {}
for name, lay in LAYOUTS.items():
    p = D @ lay                                   # p[i, t] in Z^2, unwrapped
    p60, p120 = p[:, 60], p[:, 120]
    exc_l1 = np.abs(p).sum(2)
    exc_inf = np.abs(p).max(2)
    # excursion with the drift taken out is the same question for (i); report raw for t <= 60 and over 240
    m2 = np.einsum('itk,itl->tkl', p, p)          # sum over roots of p p^T (integers); mean = /240
    mean = p.sum(0)
    ent = dict(
        back_after_60=bool((p60 == 0).all()), back_after_30=bool((p[:, 30] == 0).all()),
        drift60_histogram={str(tuple(k)): v for k, v in sorted(Counter(map(tuple, p60.tolist())).items())},
        drift120_is_twice=bool((p120 == 2 * p60).all()),
        max_excursion_L1_first_60=int(exc_l1[:, :61].max()), max_excursion_Linf_first_60=int(exc_inf[:, :61].max()),
        max_excursion_L1_240=int(exc_l1.max()), max_excursion_Linf_240=int(exc_inf.max()),
        mean_displacement_times_240_at_60=p60.sum(0).tolist(),
        second_moment_sum_over_roots=dict(t=[0, 15, 30, 45, 60, 90, 120, 180, 240],
                                          xx_xy_yy=[[int(m2[t, 0, 0]), int(m2[t, 0, 1]), int(m2[t, 1, 1])] for t in (0, 15, 30, 45, 60, 90, 120, 180, 240)]),
        second_moment_max_trace_over_240=int((m2[:, 0, 0] + m2[:, 1, 1]).max()),
        second_moment_60_periodic=bool((m2[60:] == m2[:-60]).all()))
    # exact period of the point-source state on the torus L x L: smallest n > 0, n = 0 mod 4 (the phase), with every
    # chronon back at its pixel with its root.  By trajectories (exact), then confirmed by the field below for small L.
    per = {}
    for Lsz in (8, 16, 32, 64):
        n = 0
        pos = np.zeros((240, 2), dtype=np.int64); idx = np.arange(240)
        while True:
            j = n % 4
            g = G1[idx]
            pos = (pos + g[:, None] * lay[j][None, :]) % Lsz
            idx = WPERM[idx]
            n += 1
            if n % 4 == 0 and (idx == np.arange(240)).all() and not pos.any():
                break
            if n > 60 * Lsz * 4:
                n = None; break
        per[str(Lsz)] = n
    ent['period_point_source'] = per
    PL[name] = ent
    progress(f'H(d) plate layout ({name})', f"back after 60: {ent['back_after_60']}; drift per 60: {ent['drift60_histogram']}; "
             f"max excursion L1 {ent['max_excursion_L1_240']}; period by L: {per}")
RES['Hd_plate'] = PL
# second-moment in M (space part, 3x3, in units of (1/2)^2: store 4 x) and time
spD = D @ SPACE
m3 = np.einsum('itk,itl->tkl', spD, spD)
TD = D.sum(2)
RES['Hd_M']['second_moment_space_4x_sum_over_roots'] = dict(t=[0, 30, 60, 120, 240], xx_yy_zz_xy_xz_yz=[
    [int(m3[t, 0, 0]), int(m3[t, 1, 1]), int(m3[t, 2, 2]), int(m3[t, 0, 1]), int(m3[t, 0, 2]), int(m3[t, 1, 2])] for t in (0, 30, 60, 120, 240)])
RES['Hd_M']['sum_T_squared'] = {str(t): int((TD[:, t] ** 2).sum()) for t in (0, 30, 60, 120, 240)}

# ------------------------------------------------------------------------------------------------ H(a), H(b): the field
def step_field(psi, t, lay, L):
    """psi[x, y, a] -> one tick.  Chronon (x, a) -> (x + g(a) d_j, W a)."""
    d = lay[t % 4]
    out = np.empty_like(psi)
    for g in (-2, -1, 0, 1, 2):
        sel = np.nonzero(G1 == g)[0]
        blk = psi[:, :, sel]
        if g:
            blk = np.roll(blk, shift=(g * d[0], g * d[1]), axis=(0, 1))
        out[:, :, WPERM[sel]] = blk
    return out


def unstep_field(psi, t, lay, L):
    """Inverse of the tick t -> t + 1:  psi_t(x)_a = psi_(t+1)(x + g(a) d_j)_(W a)."""
    d = lay[t % 4]
    out = np.empty_like(psi)
    for g in (-2, -1, 0, 1, 2):
        sel = np.nonzero(G1 == g)[0]
        blk = psi[:, :, WPERM[sel]]
        if g:
            blk = np.roll(blk, shift=(-g * d[0], -g * d[1]), axis=(0, 1))
        out[:, :, sel] = blk
    return out


def step_matrix_form(psi, t, lay):
    """The plan's form, literally: T psi(x) + sum_s M_s psi(x - s d_j)."""
    d = lay[t % 4]
    out = np.einsum('ab,xyb->xya', Tm.astype(np.int64), psi)
    for s in (-2, -1, 1, 2):
        out += np.einsum('ab,xyb->xya', Mm[s].astype(np.int64), np.roll(psi, shift=(s * d[0], s * d[1]), axis=(0, 1)))
    return out


ringmask = np.array([[RING_OF[i] == k for i in range(240)] for k in range(len(RINGS))])
HF = {}
for name, lay in LAYOUTS.items():
    for Lsz in (8, 16, 32, 64):
        rng = np.random.default_rng(100 + Lsz)
        ent = {}
        for start in ('point', 'random'):
            if start == 'point':
                psi0 = np.zeros((Lsz, Lsz, 240), dtype=np.int64); psi0[0, 0, :] = 1
            else:
                psi0 = rng.integers(0, 4, size=(Lsz, Lsz, 240)).astype(np.int64)
            tot0 = int(psi0.sum()); ring0 = [int(psi0[:, :, m].sum()) for m in ringmask]
            psi = psi0.copy()
            cons = True; nonneg = True; rev_ok = True; mat_ok = True
            first_return = None
            nt = NT
            for t in range(nt):
                new = step_field(psi, t, lay, Lsz)
                if Lsz <= 16 and t < 8:
                    mat_ok &= bool((step_matrix_form(psi, t, lay) == new).all())
                if t in (0, 1, 2, 3, 7, 29, 59, 119, 239):           # undo the one tick
                    rev_ok &= bool((unstep_field(new, t, lay, Lsz) == psi).all())
                psi = new
                cons &= int(psi.sum()) == tot0 and [int(psi[:, :, m].sum()) for m in ringmask] == ring0
                nonneg &= bool(psi.min() >= 0)
                if first_return is None and (t + 1) % 4 == 0 and (psi == psi0).all():
                    first_return = t + 1
                if t + 1 in (1, 7, 60, 240):                          # run all the way back from here
                    back = psi.copy()
                    for u in range(t, -1, -1):
                        back = unstep_field(back, u, lay, Lsz)
                    rev_ok &= bool((back == psi0).all())
            ent[start] = dict(total=tot0, conserved_total_and_per_ring=cons, nonnegative=nonneg, reversible_exact=rev_ok,
                              matrix_form_equals_step=(mat_ok if Lsz <= 16 else 'not run'), first_return_within_240=first_return)
        HF[f"{name}_L{Lsz}"] = ent
        progress(f'H field ({name}) L={Lsz}', f"point: {ent['point']}; random: conserved {ent['random']['conserved_total_and_per_ring']}, "
                 f"reversible {ent['random']['reversible_exact']}, returns at {ent['random']['first_return_within_240']}")
RES['H_field'] = HF

# ------------------------------------------------------------------------------------------------ (e) the .npz
rootline = np.arange(240)
np.savez_compressed(os.path.join(HERE, 'hop_paths.npz'),
                    roots=R, D=D, root_index=WPOW.T.copy(), bit=GT, hop=np.concatenate([GT[:, 1:], GT[:, 1:2] * 0 + BITS[:, [(NT + 1) % 30]]], axis=1),
                    link_of_tick=np.arange(NT + 1) % 4, space_parts_times_2=SPACE, layouts=np.stack([LAYOUTS[k] for k in ('i', 'ii', 'iii')]),
                    wperm=WPERM, g_hop=G1, ring_of=RING_OF, A_odd=A, B_even=B, T_matrix=Tm,
                    M_plus1=Mm[1], M_minus1=Mm[-1], M_plus2=Mm[2], M_minus2=Mm[-2])
progress('npz', 'hop_paths.npz written')

# ================================================================================================ X2
REFL = np.zeros((240, 240), dtype=np.int64)
for i in range(240):
    for j in range(240):
        REFL[i, j] = INDEX[tuple(int(v) for v in R[i] - P[i, j] * R[j])] if abs(P[i, j]) < 2 else (NEG[i] if True else i)
# for |P| = 2 the reflection gives -a; never used (they do not meet).
MEET = np.abs(P) == 1
ii, jj = np.meshgrid(np.arange(240), np.arange(240), indexing='ij')
img_a = np.where(MEET, REFL[ii, jj], ii)
img_b = np.where(MEET, REFL[jj, ii], jj)
code = img_a * 240 + img_b
meet_codes = code[MEET]
twice_a = np.where(MEET[img_a, img_b], REFL[img_a, img_b], img_a)
twice_b = np.where(MEET[img_a, img_b], REFL[img_b, img_a], img_b)
prod_after = P[img_a, img_b][MEET]
sizes = Counter(Counter(code.ravel().tolist()).values())
RES['X2_pair_map'] = dict(
    ordered_pairs=57600, meeting_pairs=int(MEET.sum()), fixed_pairs=int((~MEET).sum()),
    distinct_images_of_meeting_pairs=int(len(set(meet_codes.tolist()))),
    distinct_images_of_all_pairs=int(len(set(code.ravel().tolist()))),
    injective=bool(len(set(code.ravel().tolist())) == 57600),
    preimage_sizes_histogram={str(k): v for k, v in sorted(sizes.items())},
    products_after_a_meeting={str(k): v for k, v in sorted(Counter(prod_after.tolist()).items())},
    twice_equals_once=bool((twice_a == img_a).all() and (twice_b == img_b).all()),
    twice_is_identity=bool((twice_a == ii).all() and (twice_b == jj).all()),
    W_commutes_with_pair_map=bool((WPERM[img_a] == np.where(MEET[WPERM[ii], WPERM[jj]], REFL[WPERM[ii], WPERM[jj]], WPERM[ii])).all()),
    W_keeps_products=bool((P[WPERM][:, WPERM] == P).all()))
progress('X2 pair map', str({k: RES['X2_pair_map'][k] for k in ('meeting_pairs', 'distinct_images_of_meeting_pairs', 'distinct_images_of_all_pairs',
                                                                 'injective', 'twice_equals_once', 'twice_is_identity', 'products_after_a_meeting')}))


def x2_step(root, t, with_W=False):
    """Partition (this run's choice): k = t mod 4: k = 0: x pairs with x + e_1 for x_1 even; k = 1: x with x + e_2 for x_2 even;
    k = 2: x with x + e_1 for x_1 odd; k = 3: x with x + e_2 for x_2 odd.  Every pixel is in exactly one pair (L even)."""
    k = t % 4
    ax = k % 2
    par = k // 2
    L = root.shape[0]
    r = np.moveaxis(root, ax, 0)
    ia = np.arange(par, L, 2); ib = (ia + 1) % L
    a = r[ia]; b = r[ib]
    m = MEET[a, b]
    na = np.where(m, REFL[a, b], a); nb = np.where(m, REFL[b, a], b)
    out = r.copy()
    out[ia] = na; out[ib] = nb
    out = np.moveaxis(out, 0, ax)
    if with_W:
        out = WPERM[out]
    return out, int(m.sum())


# W drops out: a small case
rng = np.random.default_rng(7)
r0 = rng.integers(0, 240, size=(8, 8)); ra = r0.copy(); rb = r0.copy(); okW = True
for t in range(120):
    ra, _ = x2_step(ra, t); rb, _ = x2_step(rb, t, with_W=True)
    okW &= bool((WPOW[(t + 1) % 30][ra] == rb).all())
RES['X2_W_drops_out_L8_120_ticks'] = okW

X2 = {}
NTX = 400
for Lsz in (8, 16, 32, 64):
    for seed in (1, 2, 3):
        rng = np.random.default_rng(1000 * Lsz + seed)
        root = rng.integers(0, 240, size=(Lsz, Lsz))
        N = Lsz * Lsz
        meets = []
        frozen_at = None
        for t in range(NTX):
            root, m = x2_step(root, t)
            meets.append(m)
            if frozen_at is None and t >= 3 and sum(meets[-4:]) == 0:
                frozen_at = t - 3
        # also run on to see whether it ever freezes (cap 20000 ticks for small L)
        long_frozen = frozen_at
        tt = NTX
        cap = 20000 if Lsz <= 16 else 4000 if Lsz == 32 else 1500
        last4 = meets[-4:]
        rl = root.copy()
        while long_frozen is None and tt < cap:
            rl, m = x2_step(rl, tt); last4 = last4[1:] + [m]; tt += 1
            if sum(last4) == 0:
                long_frozen = tt - 4
        lines = len(set(min(int(v), int(NEG[v])) for v in root.ravel()))
        X2[f"L{Lsz}_seed{seed}"] = dict(
            meetings_per_pixel_per_tick=dict(first_tick=round(meets[0] / N, 4), ticks_1_40=round(sum(meets[:40]) / (40 * N), 4),
                                             ticks_100_200=round(sum(meets[100:200]) / (100 * N), 4), ticks_300_400=round(sum(meets[300:400]) / (100 * N), 4)),
            frozen_within_400_at=frozen_at, frozen_later_at=long_frozen, ran_to=tt,
            roots_in_use_at_400=int(len(set(root.ravel().tolist()))), lines_in_use_at_400=lines)
        progress(f'X2 freeze L={Lsz} seed {seed}', str(X2[f"L{Lsz}_seed{seed}"]))
RES['X2_freeze'] = X2

# damage spreading
DM = {}
for Lsz in (32, 64):
    for seed in (1, 2, 3):
        rng = np.random.default_rng(5000 * Lsz + seed)
        ra = rng.integers(0, 240, size=(Lsz, Lsz))
        for warm in range(40):                      # start from the running state, not the random one
            ra, _ = x2_step(ra, warm)
        rb = ra.copy()
        c = Lsz // 2
        rb[c, c] = (rb[c, c] + 1 + rng.integers(0, 238)) % 240
        xs = (np.arange(Lsz) - c + Lsz // 2) % Lsz - Lsz // 2
        dx, dy = np.meshgrid(xs, xs, indexing='ij')
        rows = []
        for t in range(40, 40 + NTX):
            ra, _ = x2_step(ra, t); rb, _ = x2_step(rb, t)
            diff = ra != rb
            n = int(diff.sum())
            if n == 0:
                rows.append((t - 39, 0, 0, 0, 0.0)); break
            rinf = int(np.maximum(np.abs(dx), np.abs(dy))[diff].max())
            r1 = int((np.abs(dx) + np.abs(dy))[diff].max())
            # the cone this partition allows: |dx|, |dy| each grow by one on at most two ticks of four
            fill = n / float((2 * rinf + 1) ** 2)
            rows.append((t - 39, n, rinf, r1, round(fill, 3)))
        pick = [r for r in rows if r[0] in (1, 2, 3, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 100, 200, 400)]
        unwrapped = [r for r in rows if r[2] < Lsz // 2 - 1]
        tlast = unwrapped[-1] if unwrapped else rows[0]
        DM[f"L{Lsz}_seed{seed}"] = dict(columns='ticks after the change, pixels that differ, L-inf radius, L1 radius, share of the (2r+1)^2 square',
                                        rows=pick, healed=bool(rows[-1][1] == 0),
                                        last_before_wrap=tlast, front_speed_Linf=round(tlast[2] / tlast[0], 3), front_speed_L1=round(tlast[3] / tlast[0], 3),
                                        share_differing_at_end=round(rows[-1][1] / (Lsz * Lsz), 3))
        progress(f'X2 damage L={Lsz} seed {seed}', f"speed L-inf {DM[f'L{Lsz}_seed{seed}']['front_speed_Linf']}, L1 {DM[f'L{Lsz}_seed{seed}']['front_speed_L1']}, "
                 f"last before wrap {tlast}, share differing at end {DM[f'L{Lsz}_seed{seed}']['share_differing_at_end']}")
RES['X2_damage'] = DM

RES['runtime_seconds'] = round(time.time() - T0, 1)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
PROG['done'] = True
progress('done', f"{RES['runtime_seconds']} s; results.json, hop_paths.npz")
