"""run2370 round 2: the light nuclei in bigger balls; package functions only (a scan of s: stays here)."""
import time
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
t0 = time.time()
day = {A: spin_isospin.ground_pull(A, Z)[0] for A, Z in ((2, 1), (3, 1), (4, 2))}
like = spin_isospin.ground_pull(2, 2)[0]
for A, R2 in ((3, 50), (4, 12)):
    F.hamiltonian(A, R2); print(f"[{time.time()-t0:5.0f}s] built A = {A} in R2 = {R2}: {F.hamiltonian(A, R2)[0].shape[0]} states", flush=True)
for s in (0.25, 0.30, 1/3):
    pull = lambda A, Z, s=s: 30 * (1 - s) + s * day[A]
    ratio = (30 * (1 - s) + s * like) / pull(2, 1)
    for xd in (0.88, 0.95):
        b = F.light_nuclei(xd, R2=(400, 50, 12), pull=pull)
        print(f"[{time.time()-t0:5.0f}s] s {s:.3f} x_d {xd}: B_d {b['deuteron']:.4f}  t/d {b['triton']/b['deuteron']:5.2f}  "
              f"He-4/d {b['helium-4']/b['deuteron']:6.2f}   spin-zero x_s {xd*ratio:.3f} (open threshold 0.650; a_s = -23.7 fm at 0.618)", flush=True)
