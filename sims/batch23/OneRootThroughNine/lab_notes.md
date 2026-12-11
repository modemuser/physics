# Lab Notes — J1: OneRootThroughNine

- Search before compute: `.venv/bin/python scripts/registry.py find OneVariableThroughNine TheSeriesTurnsAtNine` (`CRY-1346`, `CRY-1347`, `CRY-1353`).
- Question & prediction: Address the Batch 21 second read of `OneVariableThroughNine` (`CRY-1347`): unify E8 ring phase (`2 pi k / L`), E9 linear day level (`n -+ f d`), and E10 explicit `T10` matrix iteration `(T10^t *ᵥ lift10 α) i = c_+ u_{+,i} ρ^t + c_- u_{-,i} ρ⁻¹^t + r_i(t)` with `c_+ ≠ 0` and uniformly bounded remainder `|r_i(t)| ≤ B` in ONE Lean theorem quantified over ALL `240` E8 roots `α ∈ rl`.
- Helper calculation ([check.py](file://<local-path>)):
  - Verified exact `T10 == wordMat (cartanMat 10) [0..9]` and `T10^T C10 T10 = C10`.
  - Constructed exact degree `<= 9` integer polynomial eigenvectors `U(x)` and `Um(x)` modulo `P_10(x)` (`exact_U_poly_mod_P10: True`).
  - Checked all `240 / 240` roots in `rl` at `n = 0` (`lift10 α = (α, 0, 0)`): **every single one of the `240` roots** satisfies `|(u_-^T C10 (lift10 α))| >= 0.0211` and clears the Lipschitz interval margin on `[1.1762, 1.1764]` (`min |c_+| = 0.1187`).
- Lean proof structure ([OneRootThroughNine.lean](file://<local-path>)):
  - Tightened Lehmer root `ρ ∈ [5881/5000, 5882/5000]`.
  - Proved exact `T10R`-eigenvector equations (`uPlus_eig`, `uMinus_eig`), nullness (`uPlus_null`, `uMinus_null`), and negative pairing (`um_C10_uPlus_neg < 0`) via `List ℤ` Horner arithmetic mod `p10L`.
  - Proved `all_240_roots_margin_ok` across all `240` elements of `rl` via `decide +kernel`.
  - Proved uniform boundedness `remVec_bounded` from `C10_signature` `(9, 1)` + Cauchy-Schwarz against timelike `uPlus + uMinus` + rational inverse `M10invQ` (`decide +kernel`).
- Expected Lean result: exit `0`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`.
