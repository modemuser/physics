"""B1 PlaceAsCharge: twelve Cartan charges of E12 and re-sorting under the 35 cuts (exact)."""
import json
import sys
from fractions import Fraction as F
import sympy as sp

sys.path.insert(0, "<local-path>")
import lib_batch8 as ln8
import lib_hinge as lh

out_lines = []


def say(*args):
    s = " ".join(str(a) for a in args)
    print(s)
    out_lines.append(s)


def gs_orthogonalize(vecs, ip_fn):
    """Exact Gram-Schmidt orthogonalization (not normalized, rational vectors)."""
    basis = []
    for v in vecs:
        cur = v
        for b in basis:
            bb = ip_fn(b, b)
            assert bb != 0
            c = ip_fn(cur, b) / bb
            cur = tuple(cur[i] - c * b[i] for i in range(len(v)))
        if any(x != 0 for x in cur):
            basis.append(cur)
    return basis


# 1. Construct the 8 orthogonal E8 Cartan wires (SM basis) in 12D
# Q, Z, col1, col2, plus 4 orthogonal room wires (from lh.ROOM_BASIS)
Q12 = ln8.ext8(lh.Qv)
Z12 = ln8.ext8(lh.Zv)
col_orth = gs_orthogonalize([ln8.ext8(lh.N1), ln8.ext8(lh.N3)], ln8.ip12)
room_orth = gs_orthogonalize([ln8.ext8(r) for r in lh.ROOM_BASIS], ln8.ip12)
SM8_wires = [Q12, Z12] + col_orth + room_orth
SM8_names = ["Q", "Z", "col1", "col2", "room1", "room2", "room3", "room4"]

# Verify exact orthogonality of SM8_wires
for i in range(8):
    for j in range(8):
        p = ln8.ip12(SM8_wires[i], SM8_wires[j])
        assert (p != 0) == (i == j), (i, j, p)

# 2. Construct the 4 orthogonal link Cartan wires
q1 = ln8.lin12((F(1, 2), ln8.LINKS[0]), (F(1, 2), ln8.LINKS[1]), (F(-1, 2), ln8.LINKS[2]), (F(-1, 2), ln8.LINKS[3]))
q2 = ln8.lin12((F(1, 2), ln8.LINKS[0]), (F(-1, 2), ln8.LINKS[1]), (F(1, 2), ln8.LINKS[2]), (F(-1, 2), ln8.LINKS[3]))
q3 = ln8.lin12((F(1, 2), ln8.LINKS[0]), (F(-1, 2), ln8.LINKS[1]), (F(-1, 2), ln8.LINKS[2]), (F(1, 2), ln8.LINKS[3]))
LINK4_wires = [ln8.W12, q1, q2, q3]
LINK4_names = ["w", "q1", "q2", "q3"]

for i in range(4):
    for j in range(4):
        p = ln8.ip12(LINK4_wires[i], LINK4_wires[j])
        if i == j:
            assert p == (-12 if i == 0 else 1)
        else:
            assert p == 0

SM12_wires = SM8_wires + LINK4_wires
SM12_names = SM8_names + LINK4_names
SM12_norms = [ln8.ip12(v, v) for v in SM12_wires]
say("1. SM12 wire norms:", list(zip(SM12_names, [str(x) for x in SM12_norms])))

# Check u = (1/2) sum tau_j in the SM basis
u_pairings = [ln8.ip12(ln8.U_E8, v) for v in SM8_wires]
say("   <u, SM8_wires>:", list(zip(SM8_names, [str(x) for x in u_pairings])))
# Check t_orth (3D copies' tetrahedron) in SM basis
t_orth = [
    ln8.lin12((F(1, 2), ln8.T_TET[0]), (F(1, 2), ln8.T_TET[1]), (F(-1, 2), ln8.T_TET[2]), (F(-1, 2), ln8.T_TET[3])),
    ln8.lin12((F(1, 2), ln8.T_TET[0]), (F(-1, 2), ln8.T_TET[1]), (F(1, 2), ln8.T_TET[2]), (F(-1, 2), ln8.T_TET[3])),
    ln8.lin12((F(1, 2), ln8.T_TET[0]), (F(-1, 2), ln8.T_TET[1]), (F(-1, 2), ln8.T_TET[2]), (F(1, 2), ln8.T_TET[3])),
]
for idx, tv in enumerate(t_orth):
    assert ln8.ip12(tv, tv) == 1
    assert ln8.ip12(tv, ln8.U_E8) == 0
    for j in range(idx):
        assert ln8.ip12(tv, t_orth[j]) == 0
    tp = [ln8.ip12(tv, wv) for wv in SM8_wires]
    say(f"   <t_orth[{idx}], SM8_wires>:", [str(x) for x in tp])

# 3. Seat-aligned orthogonal 12-wire basis:
# 4D common D4 (orthogonal to tau_1..4 in E8), u, t_orth[0..2], w, q1, q2, q3
# Common D4 roots = roots in E8 orthogonal to all tau_1..4
d4_roots = [ln8.ext8(r) for r in lh.ROOTS if all(ln8.ip12(ln8.ext8(r), tk) == 0 for tk in ln8.TAU)]
assert len(d4_roots) == 24
d4_basis = []
for r in d4_roots:
    cand = gs_orthogonalize(d4_basis + [r], ln8.ip12)
    if len(cand) > len(d4_basis):
        d4_basis = cand
    if len(d4_basis) == 4:
        break
assert len(d4_basis) == 4
SEAT12_wires = d4_basis + [ln8.U_E8] + t_orth + LINK4_wires
SEAT12_names = ["D4_1", "D4_2", "D4_3", "D4_4", "u", "t1", "t2", "t3", "w", "q1", "q2", "q3"]
SEAT12_norms = [ln8.ip12(v, v) for v in SEAT12_wires]
for i in range(12):
    for j in range(12):
        p = ln8.ip12(SEAT12_wires[i], SEAT12_wires[j])
        assert (p != 0) == (i == j)
say("2. SEAT12 wire norms:", list(zip(SEAT12_names, [str(x) for x in SEAT12_norms])))

# Check Q, Z, col1, col2 in SEAT12 basis
for nm, wv in zip(["Q", "Z", "col1", "col2"], SM8_wires[:4]):
    coeffs = [ln8.ip12(wv, sw) / ln8.ip12(sw, sw) for sw in SEAT12_wires[:8]]
    say(f"   {nm} in (D4_1..4, u, t1..3):", [str(x) for x in coeffs])


def charges_of(v, wire_basis):
    return [ln8.ip12(v, wv) for wv in wire_basis]


# 4. Exact reconstruction of link coords a_1..a_4 from (<., w>, <., q1..q3>)
# Verify: for v = lambda + sum a_j n_j:
#   <v, w> = -3 T, T = sum a_j
#   <v, q1> = (a1+a2-a3-a4)/2 + (T - T) ... Wait: n_j = (1/4) w + s_j, <s_i, s_j> = delta_ij - 1/4!
#   Wait: <n_i, q1> = ( (-1) + 0 - (-1) - (-1) ) / 2? Let's compute <n_j, q_a> directly!
say("3. Link charges <n_j, (w, q1, q2, q3)>:")
for j in range(4):
    say(f"   n_{j+1}:", [str(x) for x in charges_of(ln8.LINKS[j], LINK4_wires)])

# Check exact reconstruction formula:
# a_1 = -<v,w>/12 + (1/2)(+<v,q1> + <v,q2> + <v,q3>) ... let's check signs!
# Since <n_j, q_a> = <s_j, q_a> = +-1/2? Wait: q1 = (n1+n2-n3-n4)/2:
# <n1, q1> = (0 - 1 + 1 + 1)/2 = +1/2!
# <n2, q1> = (-1 + 0 + 1 + 1)/2 = +1/2!
# <n3, q1> = (-1 - 1 + 0 + 1)/2 = -1/2!
# <n4, q1> = (-1 - 1 + 1 + 0)/2 = -1/2!
# So <v, q1> = (a1 + a2 - a3 - a4)/2, <v, q2> = (a1 - a2 + a3 - a4)/2, <v, q3> = (a1 - a2 - a3 + a4)/2,
# and <v, w> = -3(a1 + a2 + a3 + a4)!
for test_a in [(1, 0, 0, 0), (0, 1, 0, 0), (3, -1, 2, 0), (1, 1, 1, 1)]:
    vx = ln8.lin12(*[(c, ln8.LINKS[j]) for j, c in enumerate(test_a)])
    cw, cq1, cq2, cq3 = charges_of(vx, LINK4_wires)
    rec = (
        -cw / 12 + (cq1 + cq2 + cq3) / 2,
        -cw / 12 + (cq1 - cq2 - cq3) / 2,
        -cw / 12 + (-cq1 + cq2 - cq3) / 2,
        -cw / 12 + (-cq1 - cq2 + cq3) / 2,
    )
    assert rec == tuple(F(x) for x in test_a), (test_a, rec)
say("   Exact reconstruction a_j from (<., w>, <., q1..q3>) verified.")

# 5. Twelve charges of every real root class of E12
species_reps = []
for cp in (1, 2, 3, 4):
    species_reps.append((f"e_L[{cp}]", ln8.ext8(lh.copy_member("e", cp))))
for nm in ("nu", "e^c", "nu^c", "u", "d", "u^c", "d^c"):
    m = lh.copy_member(nm, 1)
    r = m[0] if isinstance(m, list) else m
    species_reps.append((f"{nm}[1]", ln8.ext8(r)))

eL1 = dict(species_reps)["e_L[1]"]
ec1 = ln8.ext8(lh.copy_member("e^c", 1))
w_plus = [ln8.ext8(r) for r in lh.ROOTS if lh.classify_root(r) == "W_boson" and lh.ip(r, lh.T3v) == 1][0]
gluon = [ln8.ext8(r) for r in lh.ROOTS if lh.classify_root(r) == "gluon"][0]
higgs12 = ln8.lin12((1, ln8.TAU[0]), (1, ln8.TAU[1]))
carrier12 = ln8.lin12((1, ln8.TAU[0]), (-1, ln8.TAU[1]))
mixed14 = ln8.lin12((1, ln8.SEATS[0]), (-1, ln8.SEATS[3]))  # tau_1 - tau_4 + n_1
step12 = ln8.lin12((1, ln8.LINKS[0]), (-1, ln8.LINKS[1]))
norm4_pair = ln8.lin12((1, eL1), (-1, ec1), (1, ln8.LINKS[0]), (1, ln8.LINKS[1]))
# Check norm4_pair is real root of E12
assert ln8.classify_e12(norm4_pair) == "real"

# Add a 3-link real root (norm-8 non-2*root E8 vector at n_1 + n_2 + n_3)
a0 = lh.ROOTS[0]
O1 = [r for r in lh.ROOTS if lh.ip(a0, r) == 0]
a1 = O1[0]
O2 = [r for r in O1 if lh.ip(a1, r) == 0]
a2 = O2[0]
O3 = [r for r in O2 if lh.ip(a2, r) == 0]
two_roots_set = {tuple(2 * x for x in r) for r in lh.ROOTS}
lam8_b = None
for r in O3:
    cand = lh.e8.add(lh.e8.add(a0, a1), lh.e8.add(a2, r))
    if cand not in two_roots_set:
        lam8_b = cand
        break
assert lam8_b is not None
three_link_real = ln8.lin12((1, ln8.ext8(lam8_b)), (1, ln8.LINKS[0]), (1, ln8.LINKS[1]), (1, ln8.LINKS[2]))
assert ln8.classify_e12(three_link_real) == "real"

samples = (
    species_reps
    + [
        ("W+", w_plus),
        ("gluon", gluon),
        ("Higgs(tau1+tau2)", higgs12),
        ("carrier(tau1-tau2)", carrier12),
        ("e_L[1]+m*n_1 (m=1)", ln8.lin12((1, eL1), (1, ln8.LINKS[0]))),
        ("mixed (tau1-tau4)+n_1", mixed14),
        ("step n_1-n_2", step12),
        ("(e_L[1]-e^c[1])+n_1+n_2", norm4_pair),
        ("norm8_b+n_1+n_2+n_3", three_link_real),
    ]
)

say("\n4. Sample 12-charges (SM12 basis):")
sample_table = {}
for label, vec in samples:
    ch = charges_of(vec, SM12_wires)
    assert ln8.classify_e12(vec) == "real"
    sample_table[label] = [str(x) for x in ch]
    say(f"   {label:26s}: {sample_table[label]}")

# 6. Re-sorting under the 35 cuts sigma_S
all_cuts = ln8.cuts_all()
reps = {
    3: (0, 3, 4, 5),   # S = {1, 4, 5, 6} (1-based)
    2: (0, 1, 3, 4),   # S = {1, 2, 4, 5}
    1: (0, 1, 2, 3),   # S = {1, 2, 3, 4}
}

def basis_dual_matrix(wire_basis):
    """Return 12x12 matrix W whose rows are the wire vectors (so charges = W * C12 * v).
    Actually, if c_i = <v, w_i> and v = sum (c_i / <w_i, w_i>) w_i, then
    c'_i = <v, w'_i> = sum_j (<w'_i, w_j> / <w_j, w_j>) c_j.
    """
    return sp.Matrix(12, 12, lambda i, j: ln8.ip12(wire_basis[i], wire_basis[j]))


def cut_transform_matrix(sigma_word, wire_basis):
    """Exact 12x12 matrix M_S such that c_S(v) = M_S c_ours(v), where c_S(v)_i = <v, sigma_S(w_i)>."""
    wires_S = [ln8.word12(sigma_word, wv) for wv in wire_basis]
    norms = [ln8.ip12(wv, wv) for wv in wire_basis]
    return sp.Matrix(12, 12, lambda i, j: ln8.ip12(wires_S[i], wire_basis[j]) / norms[j])


# Verify formula c_S(v) = M_S * c_ours(v) on a random test vector
test_v = norm4_pair
cut_matrices_sm = {}
cut_matrices_seat = {}

for k, S in reps.items():
    wd = all_cuts[S]
    S_1based = tuple(x + 1 for x in S)
    M_sm = cut_transform_matrix(wd, SM12_wires)
    M_seat = cut_transform_matrix(wd, SEAT12_wires)
    # Test on test_v
    c_ours_sm = sp.Matrix(charges_of(test_v, SM12_wires))
    c_S_sm = sp.Matrix([ln8.ip12(test_v, ln8.word12(wd, wv)) for wv in SM12_wires])
    assert M_sm * c_ours_sm == c_S_sm
    c_ours_seat = sp.Matrix(charges_of(test_v, SEAT12_wires))
    c_S_seat = sp.Matrix([ln8.ip12(test_v, ln8.word12(wd, wv)) for wv in SEAT12_wires])
    assert M_seat * c_ours_seat == c_S_seat

    # Check which SM8 wires are strictly fixed by sigma_S (row i of M_sm is e_i)
    fixed_sm = [SM12_names[i] for i in range(12) if all(M_sm[i, j] == (1 if i == j else 0) for j in range(12))]
    fixed_seat = [SEAT12_names[i] for i in range(12) if all(M_seat[i, j] == (1 if i == j else 0) for j in range(12))]
    # Check determinant and block structure
    assert abs(M_sm.det()) == 1
    assert abs(M_seat.det()) == 1

    say(f"\n5. Cut k={k}, S={S_1based} (word {wd}):")
    say(f"   Fixed SM12 wires:   {fixed_sm}")
    say(f"   Fixed SEAT12 wires: {fixed_seat}")
    say("   12x12 M_S in SM12 basis (rows = S wires, cols = our wires):")
    for i in range(12):
        say(f"     {SM12_names[i]:6s}: " + " ".join(f"{str(M_sm[i, j]):>6s}" for j in range(12)))
    say("   12x12 M_S in SEAT12 basis (rows = S wires, cols = our wires):")
    for i in range(12):
        say(f"     {SEAT12_names[i]:6s}: " + " ".join(f"{str(M_seat[i, j]):>6s}" for j in range(12)))

    cut_matrices_sm[str(k)] = [[str(M_sm[i, j]) for j in range(12)] for i in range(12)]
    cut_matrices_seat[str(k)] = [[str(M_seat[i, j]) for j in range(12)] for i in range(12)]
    # Concrete examples: cut S's links n_{S,j} and steps n_{S,1}-n_{S,2} in our coordinates
    say("   Cut S links n_{S,1..4} in our (tau_1..4, n_1..4):")
    for j in range(4):
        nSj = ln8.word12(wd, ln8.LINKS[j])
        lam8_part, a_part = ln8.dec12(nSj)
        tau_coeffs = [ln8.ip12(ln8.ext8(lam8_part), ln8.TAU[t_idx]) for t_idx in range(4)]
        say(f"     n_{{S,{j+1}}}: tau_coeffs={[str(x) for x in tau_coeffs]}, link_coeffs={[str(x) for x in a_part]}")
    step_S = ln8.word12(wd, ln8.lin12((1, ln8.LINKS[0]), (-1, ln8.LINKS[1])))
    lam8_s, a_s = ln8.dec12(step_S)
    tau_s = [ln8.ip12(ln8.ext8(lam8_s), ln8.TAU[t_idx]) for t_idx in range(4)]
    say(f"     n_{{S,1}}-n_{{S,2}}: tau_coeffs={[str(x) for x in tau_s]}, link_coeffs={[str(x) for x in a_s]}")

# Check across ALL 35 cuts which wires are fixed by ALL 35 sigma_S
fixed_all_sm = []
for i in range(12):
    w_i = SM12_wires[i]
    if all(ln8.word12(wd, w_i) == w_i for wd in all_cuts.values()):
        fixed_all_sm.append(SM12_names[i])
fixed_all_seat = []
for i in range(12):
    w_i = SEAT12_wires[i]
    if all(ln8.word12(wd, w_i) == w_i for wd in all_cuts.values()):
        fixed_all_seat.append(SEAT12_names[i])

say("\n6. Wires fixed across ALL 35 cuts:")
say("   SM12:", fixed_all_sm)
say("   SEAT12:", fixed_all_seat)

# Signature check on all 35 cuts: E8_S is positive definite (8,0), L_S is Lorentzian (3,1)
# Check common invariants: rho and u
assert all(ln8.word12(wd, ln8.RHO) == ln8.RHO for wd in all_cuts.values())
assert all(ln8.word12(wd, ln8.U_E8) == ln8.U_E8 for wd in all_cuts.values())
say("   Verified rho and u fixed by all 35 cuts.")

res = {
    "SM12_names": SM12_names,
    "SM12_norms": [str(x) for x in SM12_norms],
    "SEAT12_names": SEAT12_names,
    "SEAT12_norms": [str(x) for x in SEAT12_norms],
    "u_in_SM8": [str(x) for x in u_pairings],
    "samples_SM12": sample_table,
    "cut_matrices_SM12": cut_matrices_sm,
    "cut_matrices_SEAT12": cut_matrices_seat,
    "fixed_all_SM12": fixed_all_sm,
    "fixed_all_SEAT12": fixed_all_seat,
}
with open("<local-path>", "w") as f:
    json.dump(res, f, indent=2)
with open("<local-path>", "w") as f:
    f.write("\n".join(out_lines) + "\n")
