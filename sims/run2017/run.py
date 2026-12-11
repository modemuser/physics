"""Run 2017: Multi-clock overlap patches (E21, E29, E54, E61, E69) in E8.

Exact arithmetic only: integer matrices, sympy Rationals, Z[x], DomainMatrix.
mpmath (70 dps) used ONLY for display floats. src/python/physics/ strictly read-only.
Computes in BOTH standard and bipartite reflection orders, and tests BOTH
old_label and tick_frame_label on all 240 roots.

PYTHONPATH=. .venv/bin/python sims/run2017/run.py
"""
import sys; sys.dont_write_bytecode = True
import os, json, time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp
from sympy import Rational as R, Matrix, Poly, Symbol
from sympy.polys.matrices import DomainMatrix
import mpmath as mp

import physics.e8 as e8
import physics.labels as labels
import physics.spacetime as spacetime

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
LOG = []

def say(*args):
    s = ' '.join(str(a) for a in args)
    LOG.append(s)
    print(s, flush=True)

def frac_str(q):
    q = sp.Rational(q)
    return str(q.p) if q.q == 1 else f"{q.p}/{q.q}"

def to_float(q):
    q = sp.Rational(q)
    return float(mp.mpf(int(q.p)) / mp.mpf(int(q.q)))

x = Symbol('x')

# ------------------------------------------------------------------ Cartan & Coxeter helpers
C8 = Matrix(e8.CARTAN.tolist())
C8_inv = C8.inv()
R_LIST = list(e8.ROOTS)
R8_COLS = [Matrix(8, 1, list(r)) for r in R_LIST]

# Storey of each root (1..8)
ROOT_STOREY = {r: max(i + 1 for i, v in enumerate(r) if v != 0) for r in R_LIST}

# Verify 240-root frame identity: sum_r r r^T C8 = 60 I_8
_frame_sum = sum((rv * rv.T * C8 for rv in R8_COLS), sp.zeros(8, 8))
assert _frame_sum == 60 * sp.eye(8)

def std_order_N(N):
    return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= N] + list(range(9, N + 1))

def bip_order_N(N):
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, N + 1):
        col[i] = 1 - col[i - 1]
    return [i for i in range(1, N + 1) if col[i] == 1] + [i for i in range(1, N + 1) if col[i] == 0]

def refl_mat(C, idx0):
    n = C.shape[0]
    M = sp.eye(n)
    M[idx0, :] = M[idx0, :] - C[idx0, :]
    return M

def coxeter_cartan(C, order_1based):
    M = sp.eye(C.shape[0])
    for i in order_1based:
        M = refl_mat(C, i - 1) * M
    return M

def polyat(p_expr, M):
    n = M.shape[0]
    out = sp.zeros(n, n)
    I = sp.eye(n)
    for c in Poly(p_expr, x, domain='QQ').all_coeffs():
        out = out * M + int(c) * I
    return out

def fast_intbasis(K):
    """Exact integer row-basis of the right nullspace of integer/rational matrix K via DomainMatrix."""
    dm = DomainMatrix.from_Matrix(K).convert_to(sp.QQ)
    ns = dm.nullspace().to_Matrix()
    rows = []
    for i in range(ns.rows):
        v = ns.row(i)
        d = sp.ilcm(*[sp.fraction(e)[1] for e in v])
        rows.append(v * d)
    return Matrix.vstack(*rows) if rows else sp.zeros(0, K.shape[1])

def posdef(G):
    return all(G[:i, :i].det() > 0 for i in range(1, G.shape[0] + 1))

def hs_inner_C8(A, B):
    """C_8-Hilbert-Schmidt inner product Tr(A^* B) = Tr(C8^-1 A^T C8 B)."""
    return (C8_inv * A.T * C8 * B).trace()

def frob_inner(A, B):
    """Euclidean Frobenius inner product Tr(A^T B)."""
    return (A.T * B).trace()

# ------------------------------------------------------------------ Labels (both systems)
old_lab = {r: labels.old_label(r) for r in R_LIST}
tk_lab = {r: labels.tick_frame_label(r) for r in R_LIST}
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}

def tick_place_label(r):
    g = tk_lab[r].generation
    if g is None:
        return 'none'
    if g[0] == '1':
        return f"1:{PN[g[1]]}"
    if g[0] == '2':
        return f"2:{''.join(PN[i] for i in g[1])}"
    if g[0] == 'r':
        return f"r:{PN[g[1]]}>{PN[g[2]]}"
    return str(g)

def tick_single_place(r):
    g = tk_lab[r].generation
    if g is not None and g[0] == '1':
        return PN[g[1]]
    return None

def old_ql_group(r):
    l = old_lab[r]
    if l.generation is None:
        return 'gauge/other'
    k = l.kind.lstrip('-')
    if k in ('u', 'd', 'u^c', 'd^c'):
        return 'quark'
    if k in ('e', 'nu', 'e^c', 'nu^c'):
        return 'lepton'
    return 'other'

def tick_ql_group(r):
    k = tk_lab[r].kind
    if k in ('Q', 'Qbar', 'u^c', 'ubar(u)', 'd^c', 'dbar'):
        return 'quark'
    if k in ('L', 'Lbar', 'e^c', 'ebar'):
        return 'lepton'
    if k == 'nu^c/singlet':
        return 'singlet'
    return 'gauge/X'

# Precompute root index groups
IDX_ALL = list(range(240))
OLD_COPY_IDXS = {c: [i for i, r in enumerate(R_LIST) if old_lab[r].generation == c] for c in (1, 2, 3, 4)}
OLD_COPY_ALL_IDXS = {c: [i for i, r in enumerate(R_LIST) if old_lab[r].generation in (c, -c)] for c in (1, 2, 3, 4)}
OLD_QL_IDXS = {
    'quark': [i for i, r in enumerate(R_LIST) if old_ql_group(r) == 'quark'],
    'lepton': [i for i, r in enumerate(R_LIST) if old_ql_group(r) == 'lepton'],
}
OLD_MATTER_KINDS = ['nu', 'e', 'u', 'd', 'nu^c', 'e^c', 'u^c', 'd^c']
OLD_KIND_IDXS = {kd: [i for i, r in enumerate(R_LIST) if old_lab[r].kind == kd] for kd in OLD_MATTER_KINDS}
TK_QL_IDXS = {
    'quark': [i for i, r in enumerate(R_LIST) if tick_ql_group(r) == 'quark'],
    'lepton': [i for i, r in enumerate(R_LIST) if tick_ql_group(r) == 'lepton'],
    'singlet': [i for i, r in enumerate(R_LIST) if tick_ql_group(r) == 'singlet'],
    'gauge/X': [i for i, r in enumerate(R_LIST) if tick_ql_group(r) == 'gauge/X'],
}
TK_SINGLE_PLACE_IDXS = {p: [i for i, r in enumerate(R_LIST) if tick_single_place(r) == p] for p in ('1', '2', '3', '4', 'X')}
TK_EC_BY_PLACE = {p: [i for i, r in enumerate(R_LIST) if tk_lab[r].kind == 'e^c' and tick_single_place(r) == p] for p in ('1', '2', '3', '4', 'X')}

def eval_quad_form_all(S_mat):
    """Evaluate r^T S_mat r (exact Rational) for all 240 roots. Symmetric part only matters."""
    S_sym = (S_mat + S_mat.T) / 2
    # Convert to nested integer/Fraction list for fast exact evaluation
    num_mat = [[Fr(S_sym[a, b].p, S_sym[a, b].q) for b in range(8)] for a in range(8)]
    vals = []
    for r in R_LIST:
        acc = Fr(0)
        for a in range(8):
            ra = r[a]
            if ra == 0:
                continue
            row = num_mat[a]
            s = Fr(0)
            for b in range(8):
                rb = r[b]
                if rb:
                    s += row[b] * rb
            acc += ra * s
        vals.append(acc)
    return vals

def eval_norm_sq_C8_all(M_mat):
    """Evaluate ||M_mat r||_{C_8}^2 = r^T (M_mat^T C8 M_mat) r for all 240 roots."""
    return eval_quad_form_all(M_mat.T * C8 * M_mat)

def summarize_root_values(vals):
    """Analyze a length-240 list of exact Fractions across copies, Q/L, tick places, zeros."""
    zeros = sum(1 for v in vals if v == 0)
    distinct = len(set(vals))
    vmin, vmax = min(vals), max(vals)
    vmean = sum(vals) / len(vals)

    # Old copies 1..4 (positive copies, 16 roots each)
    copy_stats = {}
    for c in (1, 2, 3, 4):
        cv = [vals[i] for i in OLD_COPY_IDXS[c]]
        copy_stats[str(c)] = {
            "min": str(min(cv)), "max": str(max(cv)),
            "mean": str(sum(cv) / len(cv)),
            "n_distinct": len(set(cv)),
            "n_zeros": sum(1 for v in cv if v == 0),
        }
    c1_sorted = sorted(vals[i] for i in OLD_COPY_IDXS[1])
    copies_equal_c1 = [sorted(vals[i] for i in OLD_COPY_IDXS[c]) == c1_sorted for c in (1, 2, 3, 4)]
    copy_ranges = [(min(vals[i] for i in OLD_COPY_IDXS[c]), max(vals[i] for i in OLD_COPY_IDXS[c])) for c in (1, 2, 3, 4)]
    copies_disjoint = all(
        copy_ranges[a][1] < copy_ranges[b][0] or copy_ranges[b][1] < copy_ranges[a][0]
        for a in range(4) for b in range(a + 1, 4)
    )

    # Old quark vs lepton
    qv_old = [vals[i] for i in OLD_QL_IDXS['quark']]
    lv_old = [vals[i] for i in OLD_QL_IDXS['lepton']]
    old_ql_disjoint = (max(qv_old) < min(lv_old)) or (max(lv_old) < min(qv_old))

    # Old kind means
    old_kind_means = {}
    for kd in OLD_MATTER_KINDS:
        kv = [vals[i] for i in OLD_KIND_IDXS[kd]]
        old_kind_means[kd] = str(sum(kv) / len(kv))

    # Tick quark vs lepton
    qv_tk = [vals[i] for i in TK_QL_IDXS['quark']]
    lv_tk = [vals[i] for i in TK_QL_IDXS['lepton']]
    tk_ql_disjoint = (max(qv_tk) < min(lv_tk)) or (max(lv_tk) < min(qv_tk))

    # Tick 5 single places (1,2,3,4,X: 16 roots each) & e^c at each place
    tk_place_stats = {}
    for p in ('1', '2', '3', '4', 'X'):
        pv = [vals[i] for i in TK_SINGLE_PLACE_IDXS[p]]
        ec_v = [vals[i] for i in TK_EC_BY_PLACE[p]]
        assert len(ec_v) == 1
        tk_place_stats[p] = {
            "min": str(min(pv)), "max": str(max(pv)),
            "mean": str(sum(pv) / len(pv)),
            "n_distinct": len(set(pv)),
            "e_c": str(ec_v[0]),
        }
    p1_sorted = sorted(vals[i] for i in TK_SINGLE_PLACE_IDXS['1'])
    places_equal_p1 = [sorted(vals[i] for i in TK_SINGLE_PLACE_IDXS[p]) == p1_sorted for p in ('1', '2', '3', '4', 'X')]

    # Check if function of tick kind alone
    by_tk_kind = defaultdict(set)
    for i, r in enumerate(R_LIST):
        by_tk_kind[tk_lab[r].kind].add(vals[i])
    is_fn_of_tk_kind = all(len(s) == 1 for s in by_tk_kind.values())

    return {
        "n_distinct": distinct,
        "n_zeros": zeros,
        "min": str(vmin), "max": str(vmax), "mean": str(vmean),
        "old_copies": copy_stats,
        "old_copies_equal_c1": copies_equal_c1,
        "old_copies_disjoint": copies_disjoint,
        "old_quark_range": [str(min(qv_old)), str(max(qv_old))],
        "old_quark_mean": str(sum(qv_old) / len(qv_old)),
        "old_lepton_range": [str(min(lv_old)), str(max(lv_old))],
        "old_lepton_mean": str(sum(lv_old) / len(lv_old)),
        "old_ql_disjoint": old_ql_disjoint,
        "old_kind_means": old_kind_means,
        "tick_quark_range": [str(min(qv_tk)), str(max(qv_tk))],
        "tick_quark_mean": str(sum(qv_tk) / len(qv_tk)),
        "tick_lepton_range": [str(min(lv_tk)), str(max(lv_tk))],
        "tick_lepton_mean": str(sum(lv_tk) / len(lv_tk)),
        "tick_ql_disjoint": tk_ql_disjoint,
        "tick_places_1toX": tk_place_stats,
        "tick_places_equal_1": places_equal_p1,
        "is_fn_of_tick_kind": is_fn_of_tk_kind,
    }

# ------------------------------------------------------------------ Patch specifications
PATCHES = [
    (21, [2, 3, 8],      "E21: Phi_2 * Phi_3 * Phi_8"),
    (29, [2, 5, 8],      "E29: Phi_2 * Phi_5 * Phi_8"),
    (54, [3, 5, 12],     "E54: Phi_3 * Phi_5 * Phi_12 (maximal E6 patch)"),
    (61, [2, 8, 18],     "E61: Phi_2 * Phi_8 * Phi_18 (first D5+E7 patch)"),
    (69, [2, 3, 5, 8],   "E69: Phi_2 * Phi_3 * Phi_5 * Phi_8 (maximal 4-clock colour patch)"),
]

RESULTS = {"patches": {}}
t_start = time.time()

say("=" * 105)
say("RUN 2017: MULTI-CLOCK OVERLAP PATCHES (E21, E29, E54, E61, E69) IN E8")
say("=" * 105)

for N, clocks, desc in PATCHES:
    t0 = time.time()
    say("\n" + "#" * 105)
    say(f"PATCH {desc}  (N = {N}, clocks = {clocks})")
    say("#" * 105)

    CN = Matrix(spacetime.cartan(N))
    patch_res = {"N": N, "clocks": clocks, "desc": desc, "orders": {}}

    for ord_name, ord_fn in (("standard", std_order_N), ("bipartite", bip_order_N)):
        t_ord = time.time()
        say(f"\n--- Order: {ord_name} ---")
        cN = coxeter_cartan(CN, ord_fn(N))
        assert cN.T * CN * cN == CN

        # 1. Construct exact pockets, projectors Pi_m, and E8 restrictions
        pockets = {}
        for m in clocks:
            phi_m = sp.cyclotomic_poly(m, x)
            deg_m = int(sp.totient(m))
            K_m = polyat(phi_m, cN)
            B_m = fast_intbasis(K_m)
            assert B_m.shape[0] == deg_m, f"E{N} Phi_{m}: got dim {B_m.shape[0]} != {deg_m}"
            assert (K_m * B_m.T).is_zero_matrix
            G_m = B_m * CN * B_m.T
            assert posdef(G_m), f"E{N} Phi_{m} not posdef!"
            G_m_inv = G_m.inv()
            Pi_m = B_m.T * G_m_inv * B_m * CN

            # Verify projector identities in full E_N
            assert Pi_m * Pi_m == Pi_m
            assert CN * Pi_m == Pi_m.T * CN
            assert cN * Pi_m == Pi_m * cN

            zero_nodes = [j + 1 for j in range(N) if all(B_m[r_i, j] == 0 for r_i in range(deg_m))]
            node9_zero = (9 in zero_nodes)

            # Literal [:8,:8] restrictions
            Pi_slice = Pi_m[:8, :8]
            Q_slice = (cN * Pi_m)[:8, :8]

            # Exact C_N-orthogonal projection back to E_8 (C8-self-adjoint / C8-operator)
            F_m = (CN * Pi_m)[:8, :8]
            assert F_m == F_m.T
            Pi_E8 = C8_inv * F_m
            Q_E8 = C8_inv * (CN * cN * Pi_m)[:8, :8]

            # Verify trace identity with 240 roots: sum n_m(r) == 60 * Tr(Pi_E8)
            n_vals = eval_quad_form_all(F_m)
            assert Fr(sum(n_vals)) == 60 * Fr(Pi_E8.trace().p, Pi_E8.trace().q)

            # Check if Pi_slice equals Pi_E8
            slice_eq_E8 = (Pi_slice == Pi_E8)

            # Gram spectrum of Pi_E8 (eigenvalues / trace / rank)
            tr_Pi_slice = Pi_slice.trace()
            tr_Pi_E8 = Pi_E8.trace()
            rk_E8 = F_m.rank()

            pockets[m] = dict(
                m=m, deg=deg_m, zero_nodes=zero_nodes, node9_zero=node9_zero,
                Pi_m=Pi_m, Pi_slice=Pi_slice, Q_slice=Q_slice,
                F_m=F_m, Pi_E8=Pi_E8, Q_E8=Q_E8,
                n_vals=n_vals,
                rk_E8=rk_E8, slice_eq_E8=slice_eq_E8,
                tr_Pi_slice=tr_Pi_slice, tr_Pi_E8=tr_Pi_E8,
            )
            say(f"  Phi_{m:<2d} (dim {deg_m}): node9_zero={node9_zero}, rk_E8={rk_E8}, "
                f"Tr(Pi_slice)={frac_str(tr_Pi_slice)} ({to_float(tr_Pi_slice):.6f}), "
                f"Tr(Pi_E8)={frac_str(tr_Pi_E8)} ({to_float(tr_Pi_E8):.6f}), "
                f"slice==E8? {slice_eq_E8}, zero[:12]={ [z for z in zero_nodes if z <= 12] }")

        # Verify mutual orthogonality in full Q^N
        for i in range(len(clocks)):
            for j in range(i + 1, len(clocks)):
                m1, m2 = clocks[i], clocks[j]
                assert (pockets[m1]['Pi_m'] * pockets[m2]['Pi_m']).is_zero_matrix
                assert (pockets[m1]['Pi_m'].T * CN * pockets[m2]['Pi_m']).is_zero_matrix
        say(f"  [Verified Pi_m1 * Pi_m2 == 0 in Q^{N} for all {len(clocks)*(len(clocks)-1)//2} pairs]")

        # 2. Pairwise E8 Gram overlaps & commutators
        pair_res = {}
        say("\n  Pairwise E8 Gram overlaps & commutators:")
        for i in range(len(clocks)):
            for j in range(i + 1, len(clocks)):
                m1, m2 = clocks[i], clocks[j]
                p1, p2 = pockets[m1], pockets[m2]

                tr_slice = (p1['Pi_slice'] * p2['Pi_slice']).trace()
                tr_E8 = (p1['Pi_E8'] * p2['Pi_E8']).trace()
                # Also C8-HS inner product of Pi_slice's
                hs_Pi_slice = hs_inner_C8(p1['Pi_slice'], p2['Pi_slice'])
                tr_Q_slice = (p1['Q_slice'] * p2['Q_slice']).trace()
                hs_Q_slice = hs_inner_C8(p1['Q_slice'], p2['Q_slice'])

                comm_Q = p1['Q_slice'] * p2['Q_slice'] - p2['Q_slice'] * p1['Q_slice']
                comm_Q_E8 = p1['Q_E8'] * p2['Q_E8'] - p2['Q_E8'] * p1['Q_E8']
                comm_Pi_slice = p1['Pi_slice'] * p2['Pi_slice'] - p2['Pi_slice'] * p1['Pi_slice']
                comm_Pi_E8 = p1['Pi_E8'] * p2['Pi_E8'] - p2['Pi_E8'] * p1['Pi_E8']

                n_comm_Q_hs = hs_inner_C8(comm_Q, comm_Q)
                n_comm_Q_frob = frob_inner(comm_Q, comm_Q)
                n_comm_Q_E8_hs = hs_inner_C8(comm_Q_E8, comm_Q_E8)
                n_comm_Pi_slice_hs = hs_inner_C8(comm_Pi_slice, comm_Pi_slice)
                n_comm_Pi_E8_hs = hs_inner_C8(comm_Pi_E8, comm_Pi_E8)
                n_comm_Pi_E8_frob = frob_inner(comm_Pi_E8, comm_Pi_E8)

                say(f"    (Phi_{m1}, Phi_{m2}): "
                    f"Tr(Pi_E8_1 Pi_E8_2) = {frac_str(tr_E8)} ({to_float(tr_E8):.6e}) | "
                    f"Tr(Pi_sl_1 Pi_sl_2) = {frac_str(tr_slice)} ({to_float(tr_slice):.6e})")
                say(f"       ||[Q_sl_1, Q_sl_2]||_HS^2 = {frac_str(n_comm_Q_hs)} ({to_float(n_comm_Q_hs):.6e}), "
                    f"Frob^2 = {frac_str(n_comm_Q_frob)} | "
                    f"||[Q_E8_1, Q_E8_2]||_HS^2 = {frac_str(n_comm_Q_E8_hs)} ({to_float(n_comm_Q_E8_hs):.6e})")
                say(f"       ||[Pi_E8_1, Pi_E8_2]||_HS^2 = {frac_str(n_comm_Pi_E8_hs)} ({to_float(n_comm_Pi_E8_hs):.6e}), "
                    f"Frob^2 = {frac_str(n_comm_Pi_E8_frob)} | "
                    f"||[Pi_sl_1, Pi_sl_2]||_HS^2 = {frac_str(n_comm_Pi_slice_hs)} ({to_float(n_comm_Pi_slice_hs):.6e})")

                # Root evaluations for this pair
                # a) Sum of pocket norms: n1(r) + n2(r)
                vals_sum_n = [a + b for a, b in zip(p1['n_vals'], p2['n_vals'])]
                # b) Symmetrized Pi_E8 product (anticommutator): <r, {Pi_E8_1, Pi_E8_2} r>_C8 = 2 r^T F1 C8^-1 F2 r
                F_anti_E8 = p1['F_m'] * C8_inv * p2['F_m'] + p2['F_m'] * C8_inv * p1['F_m']
                vals_anti_Pi_E8 = eval_quad_form_all(F_anti_E8)
                # c) Commutator norm on roots: ||[Q_sl_1, Q_sl_2] r||_C8^2 and ||[Pi_E8_1, Pi_E8_2] r||_C8^2
                vals_comm_Q_norm = eval_norm_sq_C8_all(comm_Q)
                vals_comm_Pi_E8_norm = eval_norm_sq_C8_all(comm_Pi_E8)
                # d) Coupled Q_slice sum norm and anticommutator quadratic form
                vals_Q_sum_norm = eval_norm_sq_C8_all(p1['Q_slice'] + p2['Q_slice'])
                S_Q_anti = C8 * (p1['Q_slice'] * p2['Q_slice'] + p2['Q_slice'] * p1['Q_slice'])
                vals_Q_anti_form = eval_quad_form_all(S_Q_anti)

                pair_key = f"{m1}_{m2}"
                pair_res[pair_key] = {
                    "m1": m1, "m2": m2,
                    "Tr_Pi_E8": frac_str(tr_E8), "Tr_Pi_E8_float": to_float(tr_E8),
                    "Tr_Pi_slice": frac_str(tr_slice), "Tr_Pi_slice_float": to_float(tr_slice),
                    "HS_Pi_slice": frac_str(hs_Pi_slice),
                    "Tr_Q_slice": frac_str(tr_Q_slice),
                    "HS_Q_slice": frac_str(hs_Q_slice),
                    "comm_Q_slice_HS2": frac_str(n_comm_Q_hs), "comm_Q_slice_HS2_float": to_float(n_comm_Q_hs),
                    "comm_Q_slice_Frob2": frac_str(n_comm_Q_frob),
                    "comm_Q_E8_HS2": frac_str(n_comm_Q_E8_hs), "comm_Q_E8_HS2_float": to_float(n_comm_Q_E8_hs),
                    "comm_Pi_slice_HS2": frac_str(n_comm_Pi_slice_hs),
                    "comm_Pi_E8_HS2": frac_str(n_comm_Pi_E8_hs), "comm_Pi_E8_HS2_float": to_float(n_comm_Pi_E8_hs),
                    "comm_Pi_E8_Frob2": frac_str(n_comm_Pi_E8_frob),
                    "roots_sum_n": summarize_root_values(vals_sum_n),
                    "roots_anti_Pi_E8": summarize_root_values(vals_anti_Pi_E8),
                    "roots_comm_Q_norm": summarize_root_values(vals_comm_Q_norm),
                    "roots_comm_Pi_E8_norm": summarize_root_values(vals_comm_Pi_E8_norm),
                    "roots_Q_sum_norm": summarize_root_values(vals_Q_sum_norm),
                    "roots_Q_anti_form": summarize_root_values(vals_Q_anti_form),
                }

        # 3. Single-pocket and full-patch sum operators on 240 roots
        single_root_res = {}
        for m in clocks:
            p = pockets[m]
            vals_n = p['n_vals']
            vals_Q_norm = eval_norm_sq_C8_all(p['Q_slice'])
            vals_Q_form = eval_quad_form_all(C8 * p['Q_slice'])
            single_root_res[str(m)] = {
                "n_m": summarize_root_values(vals_n),
                "Q_slice_norm2": summarize_root_values(vals_Q_norm),
                "Q_slice_form": summarize_root_values(vals_Q_form),
            }

        F_tot = sum((pockets[m]['F_m'] for m in clocks), sp.zeros(8, 8))
        Pi_E8_tot = C8_inv * F_tot
        Q_slice_tot = sum((pockets[m]['Q_slice'] for m in clocks), sp.zeros(8, 8))
        Q_E8_tot = sum((pockets[m]['Q_E8'] for m in clocks), sp.zeros(8, 8))
        vals_tot_n = eval_quad_form_all(F_tot)
        vals_tot_Q_norm = eval_norm_sq_C8_all(Q_slice_tot)
        vals_tot_Q_E8_norm = eval_norm_sq_C8_all(Q_E8_tot)

        tot_res = {
            "Tr_Pi_E8_tot": frac_str(Pi_E8_tot.trace()),
            "rk_F_tot": F_tot.rank(),
            "roots_tot_n": summarize_root_values(vals_tot_n),
            "roots_tot_Q_slice_norm2": summarize_root_values(vals_tot_Q_norm),
            "roots_tot_Q_E8_norm2": summarize_root_values(vals_tot_Q_E8_norm),
        }

        # Print root analysis summary for this order
        say("\n  Root analysis (240 roots; copies 1..4, Q vs L, tick places 1..X):")
        for m in clocks:
            sr = single_root_res[str(m)]['n_m']
            say(f"    Single n_{m}(r): distinct={sr['n_distinct']}, zeros={sr['n_zeros']}, "
                f"copy_eq_c1={sr['old_copies_equal_c1']}, copy_means={[sr['old_copies'][str(c)]['mean'] for c in (1,2,3,4)]}, "
                f"old_QL_disj={sr['old_ql_disjoint']}, tk_QL_disj={sr['tick_ql_disjoint']}, "
                f"e^c={[sr['tick_places_1toX'][p]['e_c'] for p in ('1','2','3','4','X')]}")
        for pk, pr in pair_res.items():
            for op_name in ('roots_anti_Pi_E8', 'roots_comm_Q_norm', 'roots_Q_sum_norm'):
                sr = pr[op_name]
                say(f"    Pair {pk} {op_name:20s}: dist={sr['n_distinct']:3d}, z={sr['n_zeros']:3d}, "
                    f"c_eq_c1={sr['old_copies_equal_c1']}, c_disj={sr['old_copies_disjoint']}, "
                    f"old_QL_disj={sr['old_ql_disjoint']}, tk_QL_disj={sr['tick_ql_disjoint']}, "
                    f"c_means={[round(float(Fr(sr['old_copies'][str(c)]['mean'])), 5) for c in (1,2,3,4)]}")
        sr = tot_res['roots_tot_n']
        say(f"    Total sum n_tot(r) (rk={tot_res['rk_F_tot']}): dist={sr['n_distinct']}, z={sr['n_zeros']}, "
            f"c_eq_c1={sr['old_copies_equal_c1']}, c_disj={sr['old_copies_disjoint']}, "
            f"old_QL_disj={sr['old_ql_disjoint']}, tk_QL_disj={sr['tick_ql_disjoint']}, "
            f"e^c={[sr['tick_places_1toX'][p]['e_c'] for p in ('1','2','3','4','X')]}")

        patch_res["orders"][ord_name] = {
            "pockets": {
                str(m): {
                    "dim": pockets[m]["deg"],
                    "node9_zero": pockets[m]["node9_zero"],
                    "zero_nodes_le20": [z for z in pockets[m]["zero_nodes"] if z <= 20],
                    "rk_E8": pockets[m]["rk_E8"],
                    "slice_eq_E8": pockets[m]["slice_eq_E8"],
                    "Tr_Pi_slice": frac_str(pockets[m]["tr_Pi_slice"]),
                    "Tr_Pi_E8": frac_str(pockets[m]["tr_Pi_E8"]),
                } for m in clocks
            },
            "pairs": pair_res,
            "single_roots": single_root_res,
            "total": tot_res,
            "raw_n_vals": {str(m): [str(v) for v in pockets[m]["n_vals"]] for m in clocks},
        }
        say(f"  [Finished E{N} ({ord_name}) in {time.time()-t_ord:.2f}s]")

    # Cross-order comparison (standard vs bipartite)
    say(f"\n  Cross-order check (standard vs bipartite) for E{N}:")
    s_ord = patch_res["orders"]["standard"]
    b_ord = patch_res["orders"]["bipartite"]
    cross_checks = {}
    for pk in s_ord["pairs"]:
        sp_ = s_ord["pairs"][pk]
        bp_ = b_ord["pairs"][pk]
        same_tr_E8 = (sp_["Tr_Pi_E8"] == bp_["Tr_Pi_E8"])
        same_tr_sl = (sp_["Tr_Pi_slice"] == bp_["Tr_Pi_slice"])
        same_comm_Q_hs = (sp_["comm_Q_slice_HS2"] == bp_["comm_Q_slice_HS2"])
        same_comm_Q_frob = (sp_["comm_Q_slice_Frob2"] == bp_["comm_Q_slice_Frob2"])
        same_comm_Pi_E8 = (sp_["comm_Pi_E8_HS2"] == bp_["comm_Pi_E8_HS2"])
        same_comm_Pi_E8_frob = (sp_["comm_Pi_E8_Frob2"] == bp_["comm_Pi_E8_Frob2"])
        say(f"    Pair {pk}: Tr_Pi_E8 eq? {same_tr_E8} | Tr_Pi_sl eq? {same_tr_sl} | "
            f"||[Q_sl]||_HS^2 eq? {same_comm_Q_hs} (Frob eq? {same_comm_Q_frob}) | "
            f"||[Pi_E8]||_HS^2 eq? {same_comm_Pi_E8} (Frob eq? {same_comm_Pi_E8_frob})")
        cross_checks[pk] = {
            "Tr_Pi_E8_eq": same_tr_E8,
            "Tr_Pi_slice_eq": same_tr_sl,
            "comm_Q_HS2_eq": same_comm_Q_hs,
            "comm_Q_Frob2_eq": same_comm_Q_frob,
            "comm_Pi_E8_HS2_eq": same_comm_Pi_E8,
            "comm_Pi_E8_Frob2_eq": same_comm_Pi_E8_frob,
        }
    # Check multiset equality of n_m(r) across standard and bipartite
    for m in clocks:
        ms_s = sorted(Fr(v) for v in s_ord["raw_n_vals"][str(m)])
        ms_b = sorted(Fr(v) for v in b_ord["raw_n_vals"][str(m)])
        say(f"    Clock Phi_{m}: n_m(r) 240-root multiset std==bip? {ms_s == ms_b}")
        cross_checks[f"Phi_{m}_multiset_eq"] = (ms_s == ms_b)
    # Remove bulky raw_n_vals before saving json
    for ord_nm in ("standard", "bipartite"):
        del patch_res["orders"][ord_nm]["raw_n_vals"]
    patch_res["cross_order"] = cross_checks
    RESULTS["patches"][f"E{N}"] = patch_res

with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(RESULTS, f, indent=2)
say(f"\nAll patches completed in {time.time()-t_start:.2f}s. Saved out.txt and results.json.")
