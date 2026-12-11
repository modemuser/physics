# Lab Notes — J6: CrowdTemperatureOfTheRings

- Search before compute: `.venv/bin/python scripts/registry.py find ARootPairIsNotLightLike CrowdTemperature rings` (`CRY-1382`, `CRY-1396`).
- Question & prediction: Package Batch 22's `CrowdTemperature` (`seeds23`, `12` cold, `6` equator, `4` hot, `1` limit `alpha = 0`) as one theorem in Lean, and tabulate all 23 rings with their kinds under BOTH Reading A (tick's frame, `W_2, W_3, W_5` + `SU(5)` day hypercharge `f`) and Reading B (tower / old labels, `tower/standard_model.py`).
- Implementation: [CrowdTemperatureOfTheRings.lean](file://<local-path>) + [run.py](file://<local-path>).
- Observed output:
  - `lake env lean Physics/Thermo/CrowdTemperatureOfTheRings.lean` exited `0`, zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]`.
  - Dual-label table ([out.txt](file://<local-path>)): `seeds23` vectors match `tower.e8.ROOTS` identically (`True`), counts `{cold: 12, equator: 6, hot: 4, limit: 1}`; each ring in Reading A carries one definite `SU(5)` clock sector (`W_weak`, `gluon`, `nu^c/singlet`, `e^c/ebar`, `X_leptoquark`, `L_doublet`, `u^c/d^c`, `Q_doublet`), whereas Reading B scrambles multiple SM representations onto single `W`-rings.
- Verdict: Exact formalization and explicit dual-reading dictionary verified cleanly.
