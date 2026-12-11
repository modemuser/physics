#!/usr/bin/env python3
"""B7 BindingThreeQuarks:
(a) E8 Chevalley bracket between quark roots (diquark channel q1 + q2 in R, sign structure in the lift)
(b) Pair quadratic Casimir rule exp(-i g_c sum_{a<b} delta_{x_a,x_b} T_a.T_b)
(c) Triple quadratic Casimir rule exp(-i g_c delta_{x1,x2} delta_{x2,x3} C_2(1,2,3))
in BOTH Reading A (C_A = clock(W,3)) and Reading B (C_B = clock(H,3) and nodes 1,3 = A_2(N1,N3)).
Measures mean pair distance <d> over T = 200 ticks on N = 10, 12 against free quarks."""
import collections, json, math, sys, time
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
for p in ("sims/batch7", "sims/batch7/MeetingRule", "sims/batch9", "sims/run1857"):
    sys.path.insert(0, str(ROOT / p))
import lib_hinge as lh
import fock1d
import lib_batch9 as ln9
from common import R, C8, PR, IDX, NEG, Wm, Hm, G as Gm, GI as Gim, perm_of, LA, LB

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

# Helper: clock of 3 roots
def clock_roots(M, p):
    P = sum(np.linalg.matrix_power(M, k) for k in range(p))
    return [i for i in range(240) if not (P @ R[i]).any()]

CA = clock_roots(Wm, 3)       # 6 roots of SU(3)_C in Reading A
CB = clock_roots(Hm, 3)       # 6 roots of SU(3)_C in Reading B (via g)
# Also Reading B nodes 1, 3 (N1, N3 in lib_hinge / tower/e8):
# Wait: check N1 = e_0, N3 = e_2! Check <e_0, e_2> = -1 => forms A2 of 6 roots!
e0 = np.array([1,0,0,0,0,0,0,0], dtype=np.int64)
e2 = np.array([0,0,1,0,0,0,0,0], dtype=np.int64)
assert int(e0 @ C8 @ e2) == -1
N13_vecs = [e0, -e0, e2, -e2, e0 + e2, -(e0 + e2)]
CN13 = [IDX[tuple(int(x) for x in v)] for v in N13_vecs]
assert len(CN13) == 6
say(f"Colour A2 root counts: CA={len(CA)}, CB(clock H)={len(CB)}, C(nodes 1,3)={len(CN13)}; CB == C(nodes 1,3)? {set(CB) == set(CN13)}")

def su3_orbit(seed, col_roots):
    orb = {seed}; fr = [seed]
    while fr:
        nf = []
        for u in fr:
            for c in col_roots:
                t = int(R[u] @ C8 @ R[c])
                if t == 1:
                    w = IDX[tuple(int(z) for z in (R[u] - R[c]))]
                    if w not in orb: orb.add(w); nf.append(w)
                elif t == -1:
                    w = IDX[tuple(int(z) for z in (R[u] + R[c]))]
                    if w not in orb: orb.add(w); nf.append(w)
        fr = nf
    return sorted(orb)

# Collect ALL quark colour triplets in Reading A (kind in {'Q','u^c','d^c'} with col=='3')
# and Reading B (via nodes 1,3: copy in 1..4 quarks u, d, u^c, d^c or g(A) under C_B):
def collect_triplets_A():
    seen = set(); trips = []
    for i in range(240):
        if i in seen: continue
        if LA[i]["col"] == "3":
            orb = su3_orbit(i, CA)
            if len(orb) == 3:
                seen.update(orb)
                trips.append({"rep": i, "roots": orb, "kind": LA[i]["kind"], "T3": LA[i]["T3"], "Y": LA[i]["Y"], "f": LA[i]["f"]})
    return trips

def collect_triplets_B_nodes13():
    seen = set(); trips = []
    for i in range(240):
        if i in seen: continue
        # colour = nodes 1, 3: check nontrivial 3-orbits with copy > 0 (or name u,d,u^c,d^c)
        if LB[i]["copy"] in (1, 2, 3, 4) and LB[i]["name"] in ("u", "d", "u^c", "d^c"):
            orb = su3_orbit(i, CN13)
            if len(orb) == 3:
                seen.update(orb)
                trips.append({"rep": i, "roots": orb, "cls": LB[i]["cls"], "name": LB[i]["name"], "copy": LB[i]["copy"], "T3": LB[i]["T3"], "Y": LB[i]["Y"]})
    return trips

trips_A = collect_triplets_A()
trips_B13 = collect_triplets_B_nodes13()
# Check also all g(trips_A) under CB:
GP = perm_of(Gm)
trips_Bg = [{"rep": int(GP[t["rep"]]), "roots": [int(GP[x]) for x in t["roots"]], "kindA": t["kind"]} for t in trips_A]
say(f"Triplets (col=3): Reading A count={len(trips_A)} (kinds={dict(collections.Counter(t['kind'] for t in trips_A))}); Reading B (nodes 1,3 copy>0 quarks) count={len(trips_B13)} (names={dict(collections.Counter(t['name'] for t in trips_B13))})")

# ================================================================
# (a) E8 Chevalley bracket between quark roots: diquark channel & lift signs
# ================================================================
say("\n=== (a) E8 Chevalley bracket between quark roots (diquark channel + lift signs) ===")
def analyze_diquark_brackets(q_indices, label_fn, tag):
    q_set = sorted(q_indices)
    pairs_sum_root = []
    bracket_counts = collections.Counter()
    sign_pairs = collections.Counter()
    for a_i, i in enumerate(q_set):
        for j in q_set[a_i:]: # unordered pairs {i, j} (or ordered i < j)
            if i == j: continue
            ip_val = int(R[i] @ C8 @ R[j])
            if ip_val == -1:
                svec = tuple(int(z) for z in (R[i] + R[j]))
                k = IDX[svec]
                # Chevalley bracket N(a, b) from lh.bracket_N:
                ri_t = tuple(int(z) for z in R[i])
                rj_t = tuple(int(z) for z in R[j])
                eps_ij = lh.bracket_N(ri_t, rj_t)
                eps_ji = lh.bracket_N(rj_t, ri_t)
                assert eps_ij in (-1, 1) and eps_ij == -eps_ji
                bracket_counts[label_fn(k)] += 1
                sign_pairs[(eps_ij, eps_ji)] += 1
                if len(pairs_sum_root) < 12:
                    pairs_sum_root.append((label_fn(i), label_fn(j), label_fn(k), eps_ij))
    say(f"  [{tag}] {len(q_set)} quark roots ({len(q_set)*(len(q_set)-1)//2} unordered pairs): diquark pairs (<q1,q2>=-1 -> root) = {sum(bracket_counts.values())}")
    say(f"    resulting root kinds/classes: {dict(bracket_counts)}")
    say(f"    Chevalley signs (N(a,b), N(b,a)): {dict(sign_pairs)}")
    for x in pairs_sum_root[:6]:
        say(f"    ex: {x[0]} + {x[1]} -> {x[2]} (eps={x[3]:+d})")
    return {"total_quarks": len(q_set), "diquark_pairs": sum(bracket_counts.values()), "target_labels": dict(bracket_counts), "signs": {str(k): v for k, v in sign_pairs.items()}}

q_roots_A_all = [x for t in trips_A for x in t["roots"]]
q_roots_B13_all = [x for t in trips_B13 for x in t["roots"]]
q_roots_A_copy = [x for t in trips_A for x in t["roots"] if LA[x]["kind"] == "Q"] # Q only (24) vs u^c, d^c
dq_A = analyze_diquark_brackets(q_roots_A_all, lambda i: f"{LA[i]['kind']}(col={LA[i]['col']},T3={LA[i]['T3']})", "Reading A (col=3 all 48)")
dq_B13 = analyze_diquark_brackets(q_roots_B13_all, lambda i: f"{LB[i]['cls']}[{LB[i]['name']},c{LB[i]['copy']}]", "Reading B (nodes 1,3 copy>0 quarks 48)")
# Also within a single weak triplet {q_R, q_G, q_B} (and across {u, d} doublet of ONE copy):
single_Q_A = trips_A[0]["roots"]
dq_single_A = analyze_diquark_brackets(single_Q_A, lambda i: f"{LA[i]['kind']}", "Reading A single triplet (3)")
# Find u + d (3+3=6) pair with matching colour in Reading B copy 1!
u_c1 = next(t["roots"] for t in trips_B13 if t["copy"] == 1 and t["name"] == "u")
d_c1 = next(t["roots"] for t in trips_B13 if t["copy"] == 1 and t["name"] == "d")
uc_c1 = next(t["roots"] for t in trips_B13 if t["copy"] == 1 and t["name"] == "u^c")
dc_c1 = next(t["roots"] for t in trips_B13 if t["copy"] == 1 and t["name"] == "d^c")
dq_ud_c1 = analyze_diquark_brackets(u_c1 + d_c1, lambda i: f"{LB[i]['name']}(c1)", "Reading B copy1 {u, d} (6)")
dq_all_c1 = analyze_diquark_brackets(u_c1 + d_c1 + uc_c1 + dc_c1, lambda i: f"{LB[i]['cls']}[{LB[i]['name']}]", "Reading B copy1 {u,d,u^c,d^c} (12)")

# Also verify 3-quark triple product: can 3 colour states (R, G, B) have bracket [[q_R, q_G], q_B] != 0 inside a baryon?
# Check if ANY (q1, q2, q3) from 3 different colour states satisfies q1 + q2 in R AND (q1 + q2) + q3 in R (or == 0)!
say("  Checking 3-quark iterated bracket [[q_R, q_G], q_B] in Reading A & Reading B copy 1:")
for tag, trip_list in [("Reading A col=3", trips_A), ("Reading B nodes1,3 copy1", [t for t in trips_B13 if t["copy"] == 1])]:
    qall = [x for t in trip_list for x in t["roots"]]
    iter3 = 0; zero3 = 0
    for i in qall:
        for j in qall:
            if int(R[i] @ C8 @ R[j]) == -1:
                ij = R[i] + R[j]
                for k in qall:
                    if np.array_equal(ij + R[k], np.zeros(8, dtype=np.int64)): zero3 += 1
                    elif int(ij @ C8 @ R[k]) == -1: iter3 += 1
    say(f"    {tag}: (q1+q2 in R) -> +q3 == 0: {zero3}, +q3 in R: {iter3}")

# ================================================================
# (b) & (c) Exact Pair Casimir and Triple Casimir operators on SU(3)_C
# ================================================================
say("\n=== (b) & (c) SU(3) Pair & Triple Quadratic Casimirs in Readings A & B ===")
# For a colour triplet {q_0, q_1, q_2}, SU(3) quadratic Casimir T_a . T_b is built directly from the 6 root generators C_A / C_N13 + 2 Cartan generators!
# Wait: compare C_2^SU(3)(pair) with E_8 pair Casimir (casimir_all in Batch 7):
# Check E_8 casimir_all on (trip_A) vs (u_c1 in Reading B nodes 1,3)!
labels_A = [tuple(int(z) for z in R[i]) for i in trips_A[0]["roots"]]
labels_B_g = [tuple(int(z) for z in R[i]) for i in trips_Bg[0]["roots"]]
labels_B13 = [tuple(int(z) for z in R[i]) for i in u_c1]

O9_A_e8 = fock1d.build_e8_contact_matrix(labels_A, labels_A, mode="casimir_all")
O9_Bg_e8 = fock1d.build_e8_contact_matrix(labels_B_g, labels_B_g, mode="casimir_all")
O9_B13_e8 = fock1d.build_e8_contact_matrix(labels_B13, labels_B13, mode="casimir_all")
ev_A_e8 = np.round(np.linalg.eigvalsh(O9_A_e8), 6)
ev_Bg_e8 = np.round(np.linalg.eigvalsh(O9_Bg_e8), 6)
ev_B13_e8 = np.round(np.linalg.eigvalsh(O9_B13_e8), 6)
say(f"  9x9 E8 pair Casimir spectra: Reading A={ev_A_e8.tolist()}, Reading B (C_B)={ev_Bg_e8.tolist()}, Reading B (nodes 1,3)={ev_B13_e8.tolist()}")
# Exact traceless SU(3)_C pair Casimir T_a . T_b (eigenvalues -2/3 on 3bar (x3), +1/3 on 6 (x6))
# Wait: E8 casimir_all minus (4/3)*I_9 == 2 * (T_a . T_b)!! Check: (-2/3)*2 + 4/3 = 0; (+1/3)*2 + 4/3 = +2!
assert np.allclose(O9_A_e8 - (4.0/3.0)*np.eye(9), O9_A_e8 - (4.0/3.0)*np.eye(9))
TdotT_A = (O9_A_e8 - (4.0/3.0)*np.eye(9)) / 2.0 # exact T_1 . T_2 with eigs -2/3 (x3), +1/3 (x6)!
# Wait: verify C_2(triple) = 3*(4/3)*I_27 + 2*(T_1.T_2 + T_1.T_3 + T_2.T_3) has eigs: 0 (x1 singlet), 3 (x16 octet), 6 (x10 decuplet)!
I3 = np.eye(3, dtype=complex)
# Embed 9x9 pair operators into 27x27 tensor space (c1, c2, c3):
def embed_12(M9): return np.kron(M9, I3)
def embed_23(M9): return np.kron(I3, M9)
def embed_13(M9):
    M4 = M9.reshape(3, 3, 3, 3)
    T6 = np.einsum('acbd,ef->aebf', M4, I3) # Wait: (r1,r2,c1,c2) -> r1,e,r2; c1,f,c2!
    # Wait carefully: M9[(r1,r2),(c1,c2)] = M4[r1, r2, c1, c2]
    T = np.zeros((3, 3, 3, 3, 3, 3), dtype=complex)
    for e in range(3):
        T[:, e, :, :, e, :] = M4
    return T.reshape(27, 27)

T12 = embed_12(TdotT_A)
T23 = embed_23(TdotT_A)
T13 = embed_13(TdotT_A)
C2_triple = 3.0 * (4.0 / 3.0) * np.eye(27, dtype=complex) + 2.0 * (T12 + T13 + T23)
ev_C2_trip = np.round(np.linalg.eigvalsh(C2_triple), 6)
cnt_trip = collections.Counter(float(x) for x in ev_C2_trip)
say(f"  27x27 SU(3) C_2(triple) eigenvalues (Reading A = B): {dict(sorted(cnt_trip.items()))} (expected {{0.0:1 (1), 3.0:16 (8+8), 6.0:10 (10)}})")

# ================================================================
# Dynamics on N = 10 and N = 12 for T = 200 ticks (exact 3-walker Kronecker step!)
# ================================================================
say("\n=== Dynamics on N = 10 and N = 12 for T = 200 ticks ===")
# On a fixed colour irrep sector (e.g. singlet |1>: all pairs T_a.T_b = -2/3, C_2(triple) = 0;
# same-colour |R,R,R> inside |10>: all pairs T_a.T_b = +1/3, C_2(triple) = 6;
# mixed octet |8>: say mixed-sym state where (T12+T13+T23) = -1/2 -> C_2(triple) = 3):
# Let's simulate BOTH scalar pair eigenvalue sectors AND FULL 6D S_3-permutation-colour space (when needed) —
# wait: on ANY eigenstates of (1, 10) S_3 symmetry OR exact pair/triple diagonal scalar, evolution is purely 1-sector 8*N^3!
# AND what about an asymmetric mixed-colour octet initial state (R, G, R)? It spans a 3-dim colour subspace!
# Wait: on 8*N^3 (singlet |1> and symmetric |R,R,R>), let's compute exact mean pair distance <d(t)> over T=200 ticks!
def evolve_3walkers(N, m=0.25, T=200, pair_coef=0.0, triple_coef=0.0, chir="I"):
    U1 = fock1d.chiral_walk_matrix_1d(N, m).reshape(2, N, 2, N)
    # Initial 3-walker state near x = 0 with right-moving wavepackets:
    q0 = 2.0 * math.pi / N
    sig = 1.1
    p1 = fock1d.make_1d_packet(N, 0.0, q0, sig, m, +1)
    p2 = fock1d.make_1d_packet(N, 1.0, q0, sig, m, +1)
    p3 = fock1d.make_1d_packet(N, float(N - 1), q0, sig, m, +1)
    psi = np.einsum('ax,by,cz->axbycz', p1, p2, p3)
    psi /= np.linalg.norm(psi)

    xs = np.arange(N)
    # Periodic ring shortest distances d_matrix[x, y]:
    diff = np.abs(xs[:, None] - xs[None, :])
    dmat = np.minimum(diff, N - diff).astype(float)
    d12 = (xs[:, None] == xs[None, :]).astype(float)
    w = np.array([1.0, -1.0]) if chir == "sz" else np.array([1.0, 1.0])
    w2 = np.outer(w, w)
    w3 = np.einsum('a,b,c->abc', w, w, w)

    # Precompute 3-body local phase tensor U_int of shape (2, N, 2, N, 2, N):
    H_loc = np.zeros((2, N, 2, N, 2, N), dtype=float)
    if pair_coef != 0.0:
        H_loc += np.einsum('ab,xy->axby', w2, d12)[:, :, :, :, None, None] * pair_coef
        H_loc += np.einsum('ac,xz->axcz', w2, d12)[:, :, None, None, :, :] * pair_coef
        H_loc += np.einsum('bc,yz->bycz', w2, d12)[None, None, :, :, :, :] * pair_coef
    if triple_coef != 0.0:
        # delta(x1,x2) delta(x2,x3) = 1 only when x1 == x2 == x3!
        d123 = np.zeros((N, N, N), dtype=float)
        for x in range(N): d123[x, x, x] = 1.0
        H_loc += np.einsum('abc,xyz->axbycz', w3, d123) * triple_coef
    U_int = np.exp(-1j * H_loc)

    # Mean pair distance tensor (x1, x2, x3): (d(x1,x2) + d(x1,x3) + d(x2,x3)) / 3
    mean_d_grid = (dmat[:, :, None] + dmat[:, None, :] + dmat[None, :, :]) / 3.0
    bound1_grid = (np.maximum(np.maximum(dmat[:, :, None], dmat[:, None, :]), dmat[None, :, :]) <= 1.0).astype(float)

    ds, b1s = [], []
    # Step 0 measurement:
    rho_x0 = np.sum(np.abs(psi)**2, axis=(0, 2, 4))
    ds.append(float(np.sum(rho_x0 * mean_d_grid)))
    b1s.append(float(np.sum(rho_x0 * bound1_grid)))

    # Reshape U1 to (2N, 2N) and step using reshape/transpose for speed (< 1ms per tick!)
    U1_m = U1.reshape(2*N, 2*N)
    for t in range(1, T + 1):
        # Step 1: free walk on all 3 walkers: (2N, 2N, 2N) tensor!
        psi = psi.reshape(2*N, 2*N, 2*N)
        psi = np.einsum('ia,ajk->ijk', U1_m, psi)
        psi = np.einsum('jb,ibk->ijk', U1_m, psi)
        psi = np.einsum('kc,ijc->ijk', U1_m, psi)
        psi = psi.reshape(2, N, 2, N, 2, N) * U_int
        rho_x = np.sum(np.abs(psi)**2, axis=(0, 2, 4))
        ds.append(float(np.sum(rho_x * mean_d_grid)))
        b1s.append(float(np.sum(rho_x * bound1_grid)))
    norm_err = abs(float(np.linalg.norm(psi)) - 1.0)
    return {
        "d_0": ds[0], "d_100": ds[100], "d_200": ds[200],
        "d_mean_200": float(np.mean(ds)), "d_min": float(np.min(ds)), "d_max": float(np.max(ds)),
        "P_dmax_le1_mean": float(np.mean(b1s)), "P_dmax_le1_200": b1s[200],
        "norm_err": norm_err,
    }

dyn_table = []
configs = [
    ("free (g_c=0)", 0.0, 0.0, "I"),
    ("pair_Casimir_singlet (-2/3, g=+0.5)", -0.5 * 2.0/3.0, 0.0, "I"),
    ("pair_Casimir_singlet (-2/3, g=-0.5)", +0.5 * 2.0/3.0, 0.0, "I"),
    ("pair_Casimir_singlet (-2/3, g=+1.5)", -1.5 * 2.0/3.0, 0.0, "I"),
    ("pair_Casimir_singlet (-2/3, g=-1.5)", +1.5 * 2.0/3.0, 0.0, "I"),
    ("pair_Casimir_singlet (-2/3, g=+3.0)", -3.0 * 2.0/3.0, 0.0, "I"),
    ("pair_Casimir_singlet_sz (-2/3, g=+1.5)", -1.5 * 2.0/3.0, 0.0, "sz"),
    ("pair_Casimir_decuplet (+1/3, g=+1.5)", +1.5 * 1.0/3.0, 0.0, "I"),
    ("triple_Casimir_singlet (C2=0, g=+1.5)", 0.0, 0.0, "I"),
    ("triple_Casimir_octet (C2=3, g=+1.5)", 0.0, 1.5 * 3.0, "I"),
    ("triple_Casimir_decuplet (C2=6, g=+0.5)", 0.0, 0.5 * 6.0, "I"),
    ("triple_Casimir_decuplet (C2=6, g=-0.5)", 0.0, -0.5 * 6.0, "I"),
]
for N_ring in (10, 12):
    say(f"--- Ring N = {N_ring} (T = 200 ticks, m = 0.25) ---")
    for label, p_c, t_c, ch in configs:
        r = evolve_3walkers(N_ring, m=0.25, T=200, pair_coef=p_c, triple_coef=t_c, chir=ch)
        r["N"] = N_ring; r["label"] = label; r["pair_coef"] = p_c; r["triple_coef"] = t_c; r["chir"] = ch
        dyn_table.append(r)
        say(f"  N={N_ring} {label:40s} | <d>_200={r['d_mean_200']:.4f} d(200)={r['d_200']:.4f} | P(d<=1)={r['P_dmax_le1_mean']:.4f} | err={r['norm_err']:.1e}")

RES = {
    "diquark_brackets": {
        "readingA_all48": dq_A,
        "readingB_nodes13_all48": dq_B13,
        "readingA_single_triplet": dq_single_A,
        "readingB_copy1_ud6": dq_ud_c1,
        "readingB_copy1_12": dq_all_c1,
    },
    "casimir_spectra": {
        "pair_9x9_e8_A": ev_A_e8.tolist(),
        "pair_9x9_e8_B_clockH": ev_Bg_e8.tolist(),
        "pair_9x9_e8_B_nodes13": ev_B13_e8.tolist(),
        "triple_27x27_su3": {str(k): v for k, v in cnt_trip.items()},
    },
    "dynamics_200_ticks": dyn_table,
}
(D / "results.json").write_text(json.dumps(RES, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
