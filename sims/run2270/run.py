"""Run 2270: the atom's shape from the walkers, as a 3D cloud (mixed and forward-walked)."""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

from physics import cloud

CASES = [  # (label, L, Z, alpha, state, n_e)
    ("Li 1s2 2s (2S)", 192, 3, 0.10, "2S", 3),
    ("Li without the swap sign", 192, 3, 0.10, "boson", 3),
    ("He 1s2s (3S)", 256, 2, 0.10, "1s2s_3S", 2),
    ("He 1s2p (3P)", 256, 2, 0.10, "1s2p_3P", 2),
]


def main() -> None:
    out = Path(__file__).resolve().parent
    quick = "--quick" in sys.argv
    exported = []
    for label, L, Z, a, state, ne in CASES:
        t0 = time.time()
        c = cloud.walker_cloud(L, Z, a, state, ne, n_walkers=400 if quick else 1600,
                               t_meas_ry=2.0 if quick else 8.0, forward_steps=8 if quick else 24)
        d = cloud.export_points(c)
        d["label"] = label
        exported.append(d)
        rr = cloud.ranked_radii_bohr(c)
        print(f"{label}: E = {c.energy_ry:.3f} +/- {c.se_ry:.3f} Ry; recorded {len(c.w_pure)}, "
              f"ESS pure {d['ess_pure']:.0f}; forward {c.forward_time_ry:.2f}/Ry; {time.time() - t0:.0f} s", flush=True)
        print("   mean ranked radii (a0):", [round(float(x), 2) for x in rr.mean(0)], flush=True)
        for kind in ("pure", "mixed"):
            print(f"   D(r) peaks {kind}:", [round(p, 2) for p in cloud.peaks(d['radial_' + kind])], flush=True)
        if state == "1s2p_3P":
            x_out = c.points[:, :, 0].astype(float) * a
            far = (rr[:, -1] > 2.0)
            print(f"   outer electron |x|/r (lobes along x if near 1): "
                  f"{float((abs(x_out).max(1)[far] / rr[far, -1]).mean()):.2f}", flush=True)
    cloud.write_json(exported, out / "clouds.json")
    (out / "summary.json").write_text(json.dumps(
        [{k: v for k, v in d.items() if k not in ("mixed", "pure")} for d in exported], indent=1))


if __name__ == "__main__":
    main()
