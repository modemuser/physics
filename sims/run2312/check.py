"""Run 2312 (b): is the failure of prediction 1 the corner signs? Tick-related aims with unsigned corners."""
import numpy as np
from physics import particles as P
from physics.e8 import ROOTS, INDEX
from physics.particles import feynman as F, masses as MS
from physics.modem import lens
perm = F.tick_perm(); H = MS.standing_higgs()
e = MS.select(lambda p: p.name == 'e'); L = MS.select(lambda p: p.name == 'L' and p.charge == -1)
W6 = np.linalg.matrix_power(MS._w(), 6)
for signed in (True, False):
    corners = {h: F.corner_matrix([h], signed).astype(float) for h in H}
    def m(aim):
        return np.linalg.svd(MS.block(lens.observed_day(corners, perm, lens.aimed(aim, (5,))), e, L), compute_uv=False)
    for h0 in H[:3]:
        h1 = ROOTS[int(np.argmax(W6[:, INDEX[h0]]))]
        print(f'signed={signed}: aim {P.particle(h0).places} -> {P.particle(h1).places}: max |dm| = {np.max(abs(m(h0) - m(h1))):.2e}')
    # and: is a single standing root's corner matrix carried by W6 to its image's, up to signs?
    h0 = H[0]; h1 = ROOTS[int(np.argmax(W6[:, INDEX[h0]]))]
    A, B = W6 @ corners[h0] @ W6.T, corners[h1]
    print(f'   W6 M_h0 W6^T vs M_(W6 h0): equal {np.allclose(A, B)}, equal up to sign {np.allclose(abs(A), abs(B))}')
