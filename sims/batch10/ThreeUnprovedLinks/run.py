"""B3(b) ThreeUnprovedLinks: check exact bijection & W(E8) conjugacy of all 256 W_ord."""
import collections
import itertools
import json
import re
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent

C8 = np.array([
    [ 2,  0, -1,  0,  0,  0,  0,  0],
    [ 0,  2,  0, -1,  0,  0,  0,  0],
    [-1,  0,  2, -1,  0,  0,  0,  0],
    [ 0, -1, -1,  2, -1,  0,  0,  0],
    [ 0,  0,  0, -1,  2, -1,  0,  0],
    [ 0,  0,  0,  0, -1,  2, -1,  0],
    [ 0,  0,  0,  0,  0, -1,  2, -1],
    [ 0,  0,  0,  0,  0,  0, -1,  2],
], dtype=np.int64)

C9 = np.zeros((9, 9), dtype=np.int64)
C9[:8, :8] = C8
C9[7, 8] = -1
C9[8, 7] = -1
C9[8, 8] = 2

DELTA8 = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
I8 = np.eye(8, dtype=np.int64)

# 0-based simple reflections on E8 and E9
S8 = {}
for k in range(8):
    M = np.eye(8, dtype=np.int64)
    M[k, :] -= C8[k, :]
    S8[k] = M

S9 = {}
for k in range(9):
    M = np.eye(9, dtype=np.int64)
    M[k, :] -= C9[k, :]
    S9[k] = M

# Note: NoFamilySafeTickFrame defines applyOrd9 ord v = ord.foldl (fun cur k => refl9Vec k cur) v,
# so S9[ord[-1]] @ ... @ S9[ord[0]]. WOfOrd sends e_j -> proj8(img) - DELTA8 * img[8].
def W_of_ord(ord0):
    M9 = np.eye(9, dtype=np.int64)
    for k in ord0:
        M9 = S9[k] @ M9
    return M9[:8, :8] - np.outer(DELTA8, M9[8, :8])

# Linear part on E8 of refl9Vec k is S8[k] for k < 8, and s_theta for k = 8.
S_THETA = I8 - np.outer(DELTA8, C8 @ DELTA8)

# Express s_theta as an explicit shortest word in S8[0..7] by reflecting theta to a simple root!
def word_for_s_theta():
    v = DELTA8.copy()
    prefix = []
    # Find shortest path mapping v = theta to some e_i
    while True:
        nz = [int(x) for x in v]
        if sum(abs(x) for x in nz) == 1 and sum(nz) == 1:
            base = nz.index(1)
            break
        # Pick k with <v, alpha_k> > 0 (height strictly decreases)
        ip = C8 @ v
        pos = [k for k in range(8) if ip[k] > 0]
        k = pos[0]
        v = S8[k] @ v
        prefix.append(k)
    # Then v_orig = u * e_base where u = S8[prefix[0]] ... S8[prefix[-1]],
    # so s_theta = u * S8[base] * u^{-1}.
    return prefix + [base] + list(reversed(prefix))

THETA_WORD = word_for_s_theta()
M_chk = I8.copy()
for k in THETA_WORD:
    M_chk = M_chk @ S8[k]
assert (M_chk == S_THETA).all(), "THETA_WORD failed to equal S_THETA"

# Parse the exact 256 entries (ord, b) from NoFamilySafeTickFrame.lean
lean_txt = (ROOT / "Physics/Tick/NoFamilySafeTickFrame.lean").read_text()
pat = re.compile(r"\(\[([0-9, ]+)\], v8 ([^\n]+?)\),?$")
entries = []
for line in lean_txt.splitlines():
    m = pat.search(line.strip())
    if not m:
        continue
    ord0 = [int(x.strip()) for x in m.group(1).split(",")]
    raw = m.group(2)
    b_toks = raw.replace("(", "").replace(")", "").split()
    b0 = np.array([int(x) for x in b_toks], dtype=np.int64)
    assert len(b0) == 8, (ord0, raw)
    entries.append((ord0, b0))
assert len(entries) == 256

# 8 joins of E9 (0-based): hub=3, edges (hub-side, far-side)
EDG0 = [(3, 2), (2, 0), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

def orient_of(ord0):
    pos = {k: i for i, k in enumerate(ord0)}
    return tuple(1 if pos[a] < pos[b] else 0 for a, b in EDG0)

def W9_inv_check(M):
    return np.rint(np.linalg.inv(M)).astype(np.int64)

orients_map = {}
W_mats = {}
for ord0, b0 in entries:
    bt = orient_of(ord0)
    orients_map[bt] = (ord0, b0)
    W = W_of_ord(ord0)
    assert (W @ b0 == b0).all()
    W_mats[bt] = W

# Compare W_of_ord([3,1,2,4,0,5,6,7,8]) vs TickIsThreeClocks.W!
# In TickIsThreeClocks, outOrder = [3,1,2,4,0,5,6,7,8] applies c8_out = S[8]? Wait:
# TickIsThreeClocks applies outOrder left-to-right or right-to-left:
# NoFamilySafeTickFrame's outward entry is [3,1,2,4,0,5,6,7,8] (bit = 1^8).
bt_out = (1,) * 8
ord_out, b_out = orients_map[bt_out]
W_out = W_mats[bt_out]

# Check parity against TickIsThreeClocks W = S_THETA @ S0 @ S4 @ S2 @ S1 @ S3 @ S5 @ S6 @ S7?
# Let's check! In TickIsThreeClocks: c_8 = ...; S_THETA * c_8 vs W_of_ord(ord_out).
def W_from_applyOrd_rev(ord0):
    # Note: applyOrd9([a0, ..., a8]) gives S_a8 ... S_a0, whose inverse is S_a0 ... S_a8!
    W = I8.copy()
    for k in ord0:
        S_lin = S8[k] if k < 8 else S_THETA
        W = S_lin @ W
    return W

assert all((W_from_applyOrd_rev(ord0) == W_mats[orient_of(ord0)]).all() for ord0, _ in entries)

# BFS by source->sink flips from bt_out
def sources(bt, ord0):
    pos = {k: i for i, k in enumerate(ord0)}
    res = []
    for k in range(9):
        inc = [b if a == k else a for a, b in EDG0 if k in (a, b)]
        if all(pos[k] < pos[nb] for nb in inc):
            res.append(k)
    return res

def flip_bt(bt, node):
    bl = list(bt)
    for i, (a, b) in enumerate(EDG0):
        if node in (a, b):
            bl[i] = 1 - bl[i]
    return tuple(bl)

# If W_old = S_a8 ... S_a1 S_k and k is a source (applied first in foldl, so rightmost),
# then S_k W_old S_k = S_k S_a8 ... S_a1 (k applied LAST, so sink!).
conj = {bt_out: []}
q = collections.deque([bt_out])
while q:
    bt = q.popleft()
    ord0, _ = orients_map[bt]
    for k in sources(bt, ord0):
        nb = flip_bt(bt, k)
        if nb not in conj:
            # Since W_nb = S_k W_bt S_k, and conj[bt] has G_bt W_bt G_bt^-1 = W_out,
            # we want G_nb = G_bt S_k so G_nb W_nb G_nb^-1 = G_bt (S_k W_nb S_k) G_bt^-1 = W_out!
            conj[nb] = conj[bt] + [k]
            q.append(nb)

assert len(conj) == 256

# Convert every E9 flip sequence to a pure E8 simple-reflection word g_word (list in 0..7)
def mat8_of_word(wd):
    M = I8.copy()
    for k in wd:
        M = M @ S8[k]
    return M

conj_results = {}
all_conj_ok = True
b_sign_counts = collections.Counter()
max_e8_word_len = 0
for bt, (ord0, b0) in orients_map.items():
    e9_wd = conj[bt]
    e8_wd = []
    for k in e9_wd:
        if k < 8:
            e8_wd.append(k)
        else:
            e8_wd.extend(THETA_WORD)
    G = mat8_of_word(e8_wd)
    Ginv = mat8_of_word(list(reversed(e8_wd)))
    assert (G @ Ginv == I8).all()
    ok_W = bool((G @ W_mats[bt] @ Ginv == W_out).all())
    if not ok_W:
        all_conj_ok = False
    Gb = G @ b0
    if (Gb == b_out).all():
        bs = "+1"
    elif (Gb == -b_out).all():
        bs = "-1"
    else:
        bs = "other"
    b_sign_counts[bs] += 1
    max_e8_word_len = max(max_e8_word_len, len(e8_wd))
    conj_results["".join(map(str, bt))] = {
        "ord": ord0,
        "e9_flip_len": len(e9_wd),
        "e8_word_len": len(e8_wd),
        "b_sign": bs,
        "ok": ok_W,
    }

distinct_W = len({W.tobytes() for W in W_mats.values()})

res = {
    "n_entries": len(entries),
    "n_unique_orientations": len(orients_map),
    "n_distinct_W_ord": distinct_W,
    "theta_word_len": len(THETA_WORD),
    "theta_word_0based": THETA_WORD,
    "all_256_reached_by_source_sink": len(conj) == 256,
    "all_256_conjugate_in_W_E8_to_outward": all_conj_ok,
    "b_image_sign_counts": dict(b_sign_counts),
    "max_e9_flip_len": max(len(v) for v in conj.values()),
    "max_e8_word_len": max_e8_word_len,
    "sample_outward_ord0": ord_out,
    "sample_outward_b0": b_out.tolist(),
    "sample_W_out": W_out.tolist(),
}

(OUT_DIR / "results.json").write_text(json.dumps(res, indent=2) + "\n")
lines = [
    f"B3(b) ThreeUnprovedLinks summary:",
    f"  n_entries = {res['n_entries']}, n_unique_orientations = {res['n_unique_orientations']}, n_distinct_W_ord = {res['n_distinct_W_ord']}",
    f"  theta_word (0-based E8, len {res['theta_word_len']}) = {THETA_WORD}",
    f"  all_256_reached_by_source_sink = {res['all_256_reached_by_source_sink']} (max E9 flips = {res['max_e9_flip_len']})",
    f"  all_256_conjugate_in_W_E8_to_outward = {res['all_256_conjugate_in_W_E8_to_outward']} (max E8 word len = {max_e8_word_len})",
    f"  b_image_sign_counts (G * b_ord vs +b_out / -b_out) = {dict(b_sign_counts)}",
]
(OUT_DIR / "output.txt").write_text("\n".join(lines) + "\n")
print("\n".join(lines))
