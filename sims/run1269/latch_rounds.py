"""Run 1269 side check (exact): which latch clicks make the four odds. The mixer of runs 833-845 (chord
every round, layer first), 8 slots, flush at round 3; the eighth turn fired only on the listed rounds."""
import sys, os, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as R
n = R.BOX_SLOTS; lj = int(round(R.NZ * float(R.EIGHTH_TURN)))
ph = R.layer_phases(n); x = np.arange(2 ** n); lat = lj * ((x >> (n - 2)) & 1)
def layer(w):
    w.phase(ph)
    for q in range(n): w.hadamard(q)
    w.normalize()
out = {}
for fire in [(1, 2, 3), (1, 2), (2, 3), (1, 3), (1,), (2,), (3,), ()]:
    res = []
    for c in [0, 1, 0b00010101, 255]:
        w = R.Wave(n)
        for r in range(1, 4):
            layer(w); w.flip(c); layer(w)
            if r in fire: w.phase(lat)
            w.normalize()
        k0, rows = R.prob_key(w)
        res.append(sorted([round(R.exact_real_float(q) / 2 ** k0, 6) for q in rows if any(q)], reverse=True))
    out[str(fire)] = dict(odds_float_of_exact=res[0], same_for_4_chords=all(r == res[0] for r in res),
                          exact_p2_pq=R.odds_check(R.prob_key(w), lj))
    print(fire, out[str(fire)])
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_latch.json'), 'w'), indent=1)
