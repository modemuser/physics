"""Item 2 extension (added after the first four ε, flagged): ε/16 = 0.00625 for both clock phases + smooth."""
import json, os, time
from heat951 import full949, probe949, save, log
R = []
for phase in ("random", "zero"):
    r = full949.fall_ticked(0.00625, phase=phase); f = r["full"]
    R.append(r); save("ticks16", R)
    log(f"  ticked/{phase} eps=0.00625: lambda_ray {f['lam']:.4f} ± {f['lam_se']:.4f}; {r['seconds']:.0f}s")
r = probe949.fall2(a=48, m=2.0, w=4, eps=0.00625, modes=("full", "free"), nray=6000, half=None); r["ticked"] = False
R.append(r); save("ticks16", R)
log(f"  smooth eps=0.00625: lambda_ray {r['full']['lam']:.4f} ± {r['full']['lam_se']:.4f}")
