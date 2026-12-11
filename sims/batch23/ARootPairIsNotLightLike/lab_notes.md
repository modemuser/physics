# Lab Notes — J3: ARootPairIsNotLightLike

- Search before compute: `.venv/bin/python scripts/registry.py find ARootPairIsNotLightLike CrowdTemperature rings` and `seen.py ...` (`CRY-1382`, `CRY-1396`).
- Question & prediction: Using Batch 22's `ChiOfARing`, state and prove plainly why a root pair on a `W`-ring is NOT light-like (`detRaw >= alpha * omega / 2 > 0`, placing it strictly inside the Bloch ball `blochSq < 1`), whereas the continuous `chi` sits on `det = 0`, and tabulate all `23` `W`-rings (`detRaw`, Bloch radius `r`, distance `1 - r` to the sphere).
- Implementation: [ARootPairIsNotLightLike.lean](file://<local-path>) + [run.py](file://<local-path>).
- Observed output:
  - `lake env lean Mixed/Counts/ARootPairIsNotLightLike.lean` exited `0`, zero `sorry`, zero `native_decide`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]` only across all 4 theorems (`blochSq_eq_one_sub_four_detRaw`, `interior_root_pair_not_light_like`, `continuous_chi_null_vs_interior_rings`, `limit_ring_zero_degenerate`).
  - Python 23-ring check ([out.txt](file://<local-path>)): all 22 interior rings have `0.1111 <= detRaw <= 0.2421`, Bloch radii `r in [0.1778, 0.7454]`, and strict radial gap `1 - r in [0.2546, 0.8222]` inside the ball; Ring `0` (`L=2`) is the saturated extremal `alpha = 0` point (`r = 1, detRaw = 0`, zero empty ticks).
- Verdict: The `chi`-gap answer is unequivocal: root pairs on interior `W`-rings are mixed / massive interior states, not light-like rank-1 continuous `chi`.
