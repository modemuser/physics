# N3: The Clock of Four (Machine side, E8 only)

- **Searched first:** `registry.py find "clock of four"`; `seen.py "clock of four"`; `sims/run1867/lab_notes.md`; `TheStoreysClocksOnTheRing.lean`.
- **Tested:** All machine-side order-4 candidates without per-`χ` choice:
  1. `E7`: `W7_8^3` (`F9`) and standard `E7` `A₃` / `D₄(a₁)` elements fixing `θ`.
  2. `E6`: `W6_8` (order `6`, no order `4`) vs standard `E6` Coxeter element `c₆ = s₀..s₅` (order `12`) cubed `c₆^3` (order `4`).
  3. `D4`: complete enumeration of all `192` elements of `W(D4) = ⟨s₁, s₂, s₃, s₄⟩`, filtering for order `4` and triality-invariant (`(1 2 4)`-commuting) elements.
  4. `4`-cycle of the four copies `C₄ ∈ S₄ = ⟨s₆, s₇, s_θ⟩` (product `s₆ s₇ s_θ` of order `4` from `run1867`).
- **Predictions (before running):**
  1. `W7_8^3` fixes `θ` (1 root pair ±`θ`, plus `12` others `1^14` on `240`), rank `4`, `117` distinct 4-tuples, not a square.
  2. `c₆^3` fixes `θ` and `α₇` (`dim(+1) = 4`), `W6_8` has order `6` (no `4`).
  3. `W(D4)` (`192` elements) contains `D4(a₁)` (order `4`, `charpoly` `(x-1)^4 (x^2+1)^2` on `ℝ⁸`, commuting with `(1 2 4)` triality) and `A₃` order-4 elements; none rotates a `χ` around `χ` alone unless `χ ∈ span(α₆, α₇, θ)^⊥`? Wait: `D4` is orthogonal to `α₆, α₇`, NOT `θ` (`⟨α₃, θ⟩ = 0` too, only `α₇` fails `E7`? No, `⟨α_0..α_6, θ⟩ = 0`, so ALL of `D4 ⊂ E7` fixes `θ`!).
  4. `C₄` (`s₆ s₇ s_θ`) fixes `40` roots (`dim(+1) = 5`), permutes the `4` copies (`128` matter roots in `32` `4`-cycles), and does NOT fix `θ` (`s_θ` moves `θ`!).
- **Results:**
  - P1 confirmed (`out.txt`): `W7_8^3` has `mult(1,-1,i)=(4,2,1)`, fixes `14` roots (including `±θ`), rank `4`, `117` distinct, not a square.
  - P2 confirmed: `W6_8` has order `6`; `c6^3` has `(4,0,2)`, fixes `24` roots (`±θ`, `±α₇`, etc.), rank `3` square (`169` distinct, `g^2=-1` on `fixed^⊥`).
  - P3 refined: `W(D4)` (`192` elements) has `84` order-4 elements in 2 classes: `D4(a1)` (`12` elements, `(4,0,2)`, fixes `24` roots, rank `3` square, `131` distinct) and `A3` (`72` elements, `(5,1,1)`, fixes `40` roots, rank `4`, `113` distinct). **0** elements commute elementwise with triality permutation `(1 2 4)` (`D4(a1)` is fixed as a conjugacy class, not elementwise).
  - P4 confirmed: `C4 = s6 s7 s_theta` has `(5,1,1)`, fixes `40` roots (does not fix `θ`), rank `4`, `147` distinct, not a square.
  - Verdict: **None** has `mult(1) = 1` (none fixes a single `χ`-line and rotates its `7`-dim perpendicular complement); all fix `4`- or `5`-dim subspaces.
- **Slips & limits:** Note `c6^3` and `D4(a1)` are rank-`3` squares because they lack `-1` eigenvalues (`mult(-1) = 0`), whereas `W7_8^3` and `C4` have `-1` eigenvalues and rank `4`. None gives per-`χ` rotation with `0` choices.
