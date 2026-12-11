import time, resource, numpy as np
from solver969 import Body, ball_mask
for R in (16, 32, 48, 64):
    for k in (0.5, 0.99):
        t=time.time(); m,H=ball_mask(R); b=Body(m,k,log=lambda s:None); tk=time.time()-t
        b.solve(); b.refine_core()
        rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e9
        print(f"R={R:3d} k={k}: P={b.P[0]} kernel {tk:.1f}s CG {b.iters} its {b.t_cg:.1f}s ({b.t_cg/b.iters:.2f}s/it) "
              f"res {b.true_res:.0e} core {b.core_iters} its {b.t_core:.1f}s gap {b.w[H,H,H]:.3e} M/(R+.5) {b.Q.sum()/np.pi/(R+.5):.4f} maxRSS {rss:.1f}GB", flush=True)
