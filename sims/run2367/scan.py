"""run2367: the spin split's size lam between SU(4) exact (0) and the full day (1); package functions only."""
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
day = {A: spin_isospin.ground_pull(A, Z)[0] for A, Z in ((2, 1), (3, 1), (4, 2))}
like = spin_isospin.ground_pull(2, 2)[0]
xc = F.threshold(R2=162)
print(f"day ground pulls {day}, spin-zero pair {like}, threshold {xc:.4f}", flush=True)
for lam in (0.5, 1/3, 0.25):
    pull = lambda A, Z, lam=lam: 30 * (1 - lam) + lam * day[A]
    single = (30 * (1 - lam) + lam * like) / pull(2, 1)
    print(f"lam = {lam:.3f}: deuteron {pull(2,1):.2f} w, spin-zero {30*(1-lam)+lam*like:.2f} w (ratio {single:.3f}), "
          f"three/four {pull(3,1):.3f} w (ratio {pull(3,1)/pull(2,1):.3f})", flush=True)
    for x in (1.2, 1.5, 2.0, 2.5, 3.0):
        b = F.light_nuclei(x, pull=pull)
        xs = x * single
        print(f"   x_d {x:3.1f}: t/d {b['triton']/b['deuteron']:5.2f}  He-4/d {b['helium-4']/b['deuteron']:6.2f}   "
              f"spin-zero pair x_s {xs:.3f} {'BOUND' if xs > xc else 'loose'}", flush=True)
# near the deuteron's threshold, where the measured deuteron sits (x_d = 1.245 x_c, run 2363)
print("near threshold", flush=True)
for lam in (1/3, 0.25, 0.2):
    pull = lambda A, Z, lam=lam: 30 * (1 - lam) + lam * day[A]
    single = (30 * (1 - lam) + lam * like) / pull(2, 1)
    for x in (0.80, 0.85, 0.88, 0.92, 0.97, 1.05):
        b = F.light_nuclei(x, pull=pull)
        xs = x * single
        print(f"lam {lam:.3f} x_d {x:4.2f} (= {x/xc:.3f} x_c): B_d {b['deuteron']:.4f}  t/d {b['triton']/b['deuteron']:5.2f}  "
              f"He-4/d {b['helium-4']/b['deuteron']:6.2f}   spin-zero x_s {xs:.3f} {'BOUND' if xs > xc else 'loose'}", flush=True)
