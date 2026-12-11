"""O1: The square's frame read along E12's four null directions.
Observer side (a reading).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
import numpy as np
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
RB = L.load_reading_b()
RA = L.load_reading_a()
roots = np.array(L.ROOTS, dtype=np.int64)
S = [None] + [L.refl8_simple(k) for k in range(1, 9)]
C4 = L.S_THETA8 @ S[8] @ S[7]
dayVec = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)

def daySum(v): return L.ip8(v, dayVec)

def classify_frame(F):
    f0, f1, f2, f3 = F
    T = f0 + f1 + f2 + f3
    e2 = f0*f1 + f0*f2 + f0*f3 + f1*f2 + f1*f3 + f2*f3
    if F == (0, 0, 0, 0):
        cls = "zero"
    elif f0 == f1 == f2 == f3:
        cls = "at_rest"
    elif e2 == 0:
        cls = "light_like"
    elif e2 > 0:
        cls = "time_like"
    else:
        cls = "space_like"
    return T, e2, cls

# Note: for copy 1..4 in RB, C4 cycles 1->4->3->2->1 so C4^{-1} cycles 1->2->3->4->1:
# Along C4^{-k}, daySum steps (a, a+1, a+2, a+3) or -daySum steps (a, a+1, a+2, a+3):
# Let's check exact signs: P6 found daySum along C4^k on copy-1 root is (F, F-1, F-2, F-3).
# Along C4^{-k} = C4^3, C4^2, C4, I: (F, F+1, F+2, F+3) or -daySum along C4^k is (-F, -F+1, -F+2, -F+3)!
by_class = Counter()
by_kind_class = defaultdict(Counter)
fixed_frames = Counter()
matter_pos_frames = defaultdict(list)
frames_e2 = Counter()
light_like_roots = []

for i, r in enumerate(roots):
    # Frame F_c4 along C4^{-k} (or C4^k): notice T and e2 are symmetric under permutation of the 4 entries!
    F = tuple(daySum(np.linalg.matrix_power(C4, k) @ r) for k in range(4))
    T, e2, cls = classify_frame(F)
    by_class[cls] += 1
    frames_e2[(cls, e2)] += 1
    if cls == "light_like":
        light_like_roots.append((i, RB["labels"][i]["name"] or RB["labels"][i]["cls"], RB["labels"][i]["copy"], F, T, e2))
    is_fixed = (C4 @ r == r).all()
    if is_fixed:
        fixed_frames[F] += 1
    rb_k = RB["labels"][i]["name"] or RB["labels"][i]["cls"]
    rb_c = RB["labels"][i]["copy"]
    by_kind_class[(rb_k, "pos" if rb_c in (1,2,3,4) else ("neg" if rb_c in (-1,-2,-3,-4) else str(rb_c)))][cls] += 1
    if rb_c in (1, 2, 3, 4):
        matter_pos_frames[(rb_k, rb_c)].append((F, T, e2, cls))

print("All 240 roots by C4-frame class:", dict(by_class))
print("40 fixed roots frames:", dict(fixed_frames))
assert sum(fixed_frames.values()) == 40
assert all(f[0] == f[1] == f[2] == f[3] for f in fixed_frames)
print("Light-like count:", len(light_like_roots))
for x in light_like_roots[:10]:
    print("  light-like sample:", x)

# Check (F, F+1, F+2, F+3) formula T = 4F+6, e2 = 6F^2 + 18F + 11 for consecutive runs:
for rb_k in sorted({k[0] for k in matter_pos_frames}):
    # Take copy 4 -> (a, a+1, a+2, a+3)? Let's check sorted frame for species orbit!
    sample = sorted({tuple(sorted(x[0])) for c in (1,2,3,4) for x in matter_pos_frames[(rb_k, c)]})
    # Check F_sorted vs (a, a+1, a+2, a+3):
    for F_s in sample:
        a = F_s[0]
        assert F_s == (a, a+1, a+2, a+3), (rb_k, F_s)
        T_s, e2_s, cls_s = classify_frame(F_s)
        assert T_s == 4*a + 6 and e2_s == 6*a*a + 18*a + 11
    print(f"Kind {rb_k:12s}: sorted orbits={[(s, sum(s), classify_frame(s)[1], classify_frame(s)[2]) for s in sample]}")

# Also check L2 latch baseline from G1 for comparison:
print("\nBy (RB kind, sector) -> C4 null-frame classes:")
for key in sorted(by_kind_class):
    print(f"  {key}: {dict(by_kind_class[key])}")

res = {
    "all240_classes": dict(by_class),
    "fixed40_frames": {str(k): int(v) for k, v in fixed_frames.items()},
    "n_light_like": len(light_like_roots),
    "light_like_samples": [{"idx": int(x[0]), "kind": x[1], "copy": x[2], "F": list(x[3]), "T": int(x[4]), "e2": int(x[5])} for x in light_like_roots],
    "by_kind_sector": {f"{k[0]}|{k[1]}": dict(v) for k, v in by_kind_class.items()},
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("O1 DONE")
