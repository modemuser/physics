# T2: degree of the forward block W: T^3 (4 pi torus) -> SU(2); net chirality at omega = 0 and at omega = pi each equals it.
import sys, numpy as np
sys.path.insert(0, '<local-path>')
from physics.walk import weyl_step, weyl_nodes, node_chirality
n = 48; h = 4*np.pi/n
ks = np.arange(n)*h + h/2
# winding density: (1/24 pi^2) eps^{abc} tr(A_a A_b A_c), A_a = W^-1 d_a W ; = (1/8 pi^2) tr(A_x [A_y, A_z])
tot = 0.0
for a in ks:
    for b in ks:
        for c in ks:
            k = np.array([a, b, c]); W = weyl_step(k); Wi = W.conj().T
            A = []
            for j in range(3):
                e = np.zeros(3); e[j] = 1e-5
                A.append(Wi @ (weyl_step(k+e) - weyl_step(k-e))/2e-5)
            tot += np.trace(A[0] @ (A[1]@A[2] - A[2]@A[1])).real
deg = tot*h**3/(8*np.pi**2)
print('degree of the forward block over the 4 pi torus (should be an integer):', deg)
nodes = weyl_nodes(); chi = [node_chirality(q) for q in nodes]
print('nodes at omega = 0 on the 4 pi torus:', len(nodes), 'chiralities', chi, 'sum', sum(chi))
