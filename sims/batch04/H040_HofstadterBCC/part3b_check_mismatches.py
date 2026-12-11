"""Quick check on the 26 butterfly fluxes where gap_tol=1e-3 merged narrow gaps (<1e-3)."""
import json
import numpy as np
from part2_bands_and_butterfly import mag_bloch_weyl_2d

with open("<local-path>") as f:
    data = json.load(f)

mismatches = data["mismatches"]
print(f"Checking {len(mismatches)} fluxes with nk=48 and finer gap tolerances...")
refined = []
for p, q, old_cnt, exp_cnt in mismatches:
    nk = 76 if q == 19 else (48 if q <= 17 else 36)
    k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    eigs = np.array([
        np.angle(np.linalg.eigvals(mag_bloch_weyl_2d(p, q, K1, K2))) % (2 * np.pi)
        for K1 in k1s for K2 in k2s
    ])
    all_ang = np.sort(eigs.ravel())
    diffs = np.append(np.diff(all_ang), (all_ang[0] + 2 * np.pi) - all_ang[-1])
    imax = int(np.argmax(diffs))
    cut = (all_ang[imax] + 0.5 * diffs[imax]) % (2 * np.pi)
    shifted = np.sort(((eigs - cut) % (2 * np.pi)) + cut, axis=1)
    mins = shifted.min(axis=0)
    maxs = shifted.max(axis=0)
    gaps = [float(mins[j+1] - maxs[j]) for j in range(2*q - 1)]
    gaps.append(float((mins[0] + 2*np.pi) - maxs[-1]))
    # Sort gaps to see the smallest nonzero ones vs exact 0s (Dirac touchings)
    sg = sorted(gaps)
    n_gt_1e7 = sum(1 for g in gaps if g > 1e-7)
    n_gt_1e6 = sum(1 for g in gaps if g > 1e-6)
    refined.append((p, q, n_gt_1e7, n_gt_1e6, exp_cnt, [round(x, 8) for x in sg[:6]]))
    print(f"  {p:2d}/{q:2d} (nk={nk}): gaps(>1e-7)={n_gt_1e7:2d}, gaps(>1e-6)={n_gt_1e6:2d}, expected={exp_cnt:2d} | smallest 6 gaps={sg[:6]}")

still_diff = [r for r in refined if r[2] != r[4]]
print("Remaining mismatches at tol=1e-7:", still_diff)
with open("<local-path>", "w") as f:
    json.dump({"refined": refined, "still_diff": still_diff}, f, indent=2)
