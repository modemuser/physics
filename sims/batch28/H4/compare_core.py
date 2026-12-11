"""Compare sims/batch28/H4/check.py bit-for-bit against src/python/physics/."""
import sys
from fractions import Fraction
sys.path.insert(0, ".")
from sims.batch28.H4 import check as H4
from physics import e8, tick, labels

assert sorted(H4.ROOTS) == sorted(e8.ROOTS), "Root set mismatch"
assert H4.THETA == e8.THETA, "Theta mismatch"
assert H4.b == tick.day_vector(), "Day vector mismatch"
assert H4.W == tick.tick_matrix().tolist(), "Tick matrix mismatch"

for r in H4.ROOTS:
    assert H4.bits_of[r] == tick.bits(r), f"Bits mismatch at {r}"
    assert H4.eq_of[r] == labels.counts(r), f"Counts mismatch at {r}"
    lb = labels.tick_frame_label(r)
    assert H4.t3_of[r] == lb.T3, f"T3 mismatch at {r}: {H4.t3_of[r]} vs {lb.T3}"
    assert H4.y_of[r] == lb.Y, f"Y mismatch at {r}: {H4.y_of[r]} vs {lb.Y}"
    assert H4.q_of[r] == lb.charge, f"Charge mismatch at {r}: {H4.q_of[r]} vs {lb.charge}"

core_tbl = {k: v["roots"] for k, v in labels.count_class_table().items()}
assert dict(H4.class_counts) == core_tbl, "Class table mismatch"
print("ALL CHECKS PASSED: H4/check.py agrees bit-for-bit with src/python/physics/ (240 roots, W, b, 30 bits, E/Q, T3, Y, q, classes).")
