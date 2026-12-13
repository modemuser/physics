import time
from physics.nuclei import spin_isospin
print("D1 dense:", spin_isospin.ground_pull(2, 1)[0], spin_isospin.ground_pull(4, 2)[0])
prev = 0.0
for k in (1, 2, 3, 4):
    t = time.time(); c = spin_isospin.crystal(k)
    print(f"k={k} A={2*k}: per pair {c['pull_per_pair']}  total {c['total']} w  gain {c['total']-prev:.4f} w  spin {c['spin']}  degeneracy {c['degeneracy']}  relations {c['relations']}  ({time.time()-t:.1f}s)", flush=True)
    prev = c["total"]
