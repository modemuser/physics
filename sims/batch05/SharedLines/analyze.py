"""A2 SharedLines: exact geometry of shared sets in S0's (T, x, y, z) coordinates."""
import json
from itertools import combinations
from pathlib import Path
import sympy as sp

# Space vectors s_0..s_3 from Physics/SpaceTime/TwoTimes.lean (matching FourNullLinks / CRY-826)
s_vecs = [
    sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2)]),
    sp.Matrix([sp.Rational(1, 2), sp.Rational(-1, 2), sp.Rational(-1, 2)]),
    sp.Matrix([sp.Rational(-1, 2), sp.Rational(1, 2), sp.Rational(-1, 2)]),
    sp.Matrix([sp.Rational(-1, 2), sp.Rational(-1, 2), sp.Rational(1, 2)]),
]

assert sum(s_vecs, sp.zeros(3, 1)) == sp.zeros(3, 1)
for i in range(4):
    for j in range(4):
        expected = sp.Rational(3, 4) if i == j else sp.Rational(-1, 4)
        assert (s_vecs[i].T * s_vecs[j])[0] == expected

def Q_fn(v):
    n = v / sp.sqrt((v.T * v)[0])
    nx, ny, nz = n[0], n[1], n[2]
    return sp.simplify(nx**2 * ny**2 + nx**2 * nz**2 + ny**2 * nz**2)

def classify_dir(v):
    """Return canonical unoriented unit direction tuple (first nonzero entry positive) and type."""
    norm = sp.sqrt((v.T * v)[0])
    u = sp.simplify(v / norm)
    for c in u:
        if c != 0:
            if c < 0:
                u = -u
            break
    nz = sum(1 for c in u if c != 0)
    kind = {1: "cube_axis", 2: "face_diagonal", 3: "body_diagonal"}[nz]
    return tuple(u), kind

# 1. Analyze k = 2 shared links (6 pairs)
k2_results = []
face_diag_dirs = set()
cube_axis_dirs = set()

for i, j in combinations(range(4), 2):
    T, m = sp.symbols("T m")
    # a_i + a_j = T, a_i - a_j = m => a_i = (T+m)/2, a_j = (T-m)/2
    a_i = (T + m) / 2
    a_j = (T - m) / 2
    x_expr = sp.simplify(a_i * s_vecs[i] + a_j * s_vecs[j])
    line_dir = sp.simplify(s_vecs[i] - s_vecs[j]) / 2  # dx/dm = (s_i - s_j)/2
    drift_vec = sp.simplify(s_vecs[i] + s_vecs[j]) / 2  # dx/dT at fixed m = (s_i + s_j)/2
    # Check orthogonality between line_dir and drift_vec
    assert (line_dir.T * drift_vec)[0] == 0
    assert sp.simplify(x_expr - (T * drift_vec + m * line_dir)) == sp.zeros(3, 1)

    ld_unit, ld_type = classify_dir(line_dir)
    dr_unit, dr_type = classify_dir(drift_vec)
    assert ld_type == "face_diagonal"
    assert dr_type == "cube_axis"
    face_diag_dirs.add(ld_unit)
    cube_axis_dirs.add(dr_unit)

    # Check discrete points for T=0 and T=1 (integer a_i, a_j)
    pts_T0 = [a0 * s_vecs[i] + (-a0) * s_vecs[j] for a0 in [-1, 0, 1]]
    pts_T1 = [a0 * s_vecs[i] + (1 - a0) * s_vecs[j] for a0 in [-1, 0, 1, 2]]
    k2_results.append({
        "pair": [i + 1, j + 1],
        "num_kinds": 6,
        "x_of_T_m": [str(c) for c in x_expr],
        "line_direction_vec": [str(c) for c in (s_vecs[i] - s_vecs[j])],
        "line_direction_type": ld_type,
        "line_unit": [str(c) for c in ld_unit],
        "line_Q": str(Q_fn(line_dir)),
        "drift_per_unit_T": [str(c) for c in drift_vec],
        "drift_type": dr_type,
        "drift_unit": [str(c) for c in dr_unit],
        "drift_Q": str(Q_fn(drift_vec)),
        "line_spacing_at_fixed_T": str(sp.sqrt(((s_vecs[i] - s_vecs[j]).T * (s_vecs[i] - s_vecs[j]))[0])),
        "sample_T0_pts": [[str(c) for c in p] for p in pts_T0],
        "sample_T1_pts": [[str(c) for c in p] for p in pts_T1],
    })

assert len(face_diag_dirs) == 6
assert len(cube_axis_dirs) == 3

# 2. Analyze k = 3 shared links (4 triples, missing l)
k3_results = []
body_diag_dirs = set()
for l in range(4):
    triple = [idx for idx in range(4) if idx != l]
    a_i, a_j, a_k, T = sp.symbols("a_i a_j a_k T")
    x_3 = a_i * s_vecs[triple[0]] + a_j * s_vecs[triple[1]] + a_k * s_vecs[triple[2]]
    dot_l = sp.simplify((x_3.T * s_vecs[l])[0]).subs(a_k, T - a_i - a_j)
    assert sp.simplify(dot_l + sp.Rational(1, 4) * T) == 0
    # Orthogonal projection of x_3 onto s_l: ((x_3 . s_l) / |s_l|^2) s_l = (-T/4)/(3/4) s_l = -(T/3) s_l
    normal_offset = sp.simplify((-T / 4) / sp.Rational(3, 4) * s_vecs[l])
    # Verify rank 2 of the slice at fixed T (span of s_i - s_k, s_j - s_k)
    e1 = s_vecs[triple[0]] - s_vecs[triple[2]]
    e2 = s_vecs[triple[1]] - s_vecs[triple[2]]
    assert sp.Matrix.hstack(e1, e2).rank() == 2
    assert (e1.T * s_vecs[l])[0] == 0 and (e2.T * s_vecs[l])[0] == 0

    bd_unit, bd_type = classify_dir(-s_vecs[l])
    assert bd_type == "body_diagonal"
    body_diag_dirs.add(bd_unit)

    k3_results.append({
        "triple": [idx + 1 for idx in triple],
        "missing_link": l + 1,
        "num_kinds": 4,
        "plane_eq": f"x . s_{l+1} = -T/4",
        "normal_offset_of_T": [str(c) for c in normal_offset],
        "normal_type": bd_type,
        "normal_unit": [str(c) for c in bd_unit],
        "normal_Q": str(Q_fn(s_vecs[l])),
        "basis_in_plane": [[str(c) for c in e1], [str(c) for c in e2]],
    })

assert len(body_diag_dirs) == 4

# 3. Analyze k = 1 shared link (4 singletons)
k1_results = []
for i in range(4):
    bd_unit, bd_type = classify_dir(s_vecs[i])
    k1_results.append({
        "link": i + 1,
        "num_kinds": 4,
        "x_of_T": [str(c) for c in (sp.Symbol("T") * s_vecs[i])],
        "direction_type": bd_type,
        "unit": [str(c) for c in bd_unit],
        "Q": str(Q_fn(s_vecs[i])),
    })

# 4. Pairwise angles between all distinct unoriented directions
all_dirs = (
    [("cube_axis", d) for d in sorted(cube_axis_dirs, key=str)]
    + [("face_diagonal", d) for d in sorted(face_diag_dirs, key=str)]
    + [("body_diagonal", d) for d in sorted(body_diag_dirs, key=str)]
)
angle_table = {}
for t1, d1 in all_dirs:
    for t2, d2 in all_dirs:
        pair_key = f"{t1} -- {t2}" if t1 <= t2 else f"{t2} -- {t1}"
        cos_val = abs(sp.simplify((sp.Matrix(d1).T * sp.Matrix(d2))[0]))
        ang_deg = float(sp.N(sp.acos(cos_val) * 180 / sp.pi, 12))
        entry = (str(cos_val), round(ang_deg, 4))
        angle_table.setdefault(pair_key, set()).add(entry)

angle_summary = {k: sorted(list(v)) for k, v in sorted(angle_table.items())}

out = {
    "k2_shared_pairs": k2_results,
    "k3_shared_triples": k3_results,
    "k1_shared_singletons": k1_results,
    "distinct_direction_counts": {
        "cube_axes": len(cube_axis_dirs),
        "face_diagonals": len(face_diag_dirs),
        "body_diagonals": len(body_diag_dirs),
        "total_distinct_lines": len(cube_axis_dirs | face_diag_dirs | body_diag_dirs),
    },
    "Q_values": {
        "cube_axis": "0",
        "face_diagonal": "1/4",
        "body_diagonal": "1/3",
    },
    "pairwise_unoriented_angles": angle_summary,
}

Path("sims/batch5/SharedLines/results.json").write_text(json.dumps(out, indent=2))
print(json.dumps(out, indent=2))
