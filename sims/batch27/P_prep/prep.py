"""Verify all exact integer matrices, identities, and counts for Part P (P1-P8, P5b)."""
import sys
from pathlib import Path
from collections import Counter
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from physics.e8 import CARTAN as C8, ROOTS, inner as inner8, word as word8, THETA
from physics.lattice import cartan_en, four_links, norm_sq_en
from physics.tick import tick_matrix, STANDARD_ORDER

# Check physics.lattice exports and functions
C10 = np.array(cartan_en(10), dtype=np.int64)
C12 = np.array(cartan_en(12), dtype=np.int64)
print("C12 shape:", C12.shape, "det(C12):", round(np.linalg.det(C12)))
print("C10 shape:", C10.shape, "det(C10):", round(np.linalg.det(C10)))
fl12 = four_links(12) if callable(four_links) else None
print("four_links(12):", fl12)
