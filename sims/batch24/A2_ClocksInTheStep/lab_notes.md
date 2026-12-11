# A2: Clocks In The Step — Read-only Audit (Mixed sides)

- **Searched first:** `registry.py find "tick at E12"`, `"clock rule"`; `seen.py "tick at E12"`, `"clock rule"`.
- **Tested (read-only scan — ZERO modifications to audited files):**
  Scan `registry/`, `spine/`, `Physics/` (especially nights 16–23, gravity chapter bridges, `Rule/`, `Body/`, `Storeys/`) for every place a clock (`N`), wait, slowed/fractional step, or place-dependent coin / ruler table (`psi^2(r)`, `n_p`) is put into a step.
  Classify each into `machine-side statement inside it`, `observer-side reading`, or `mixed`.
- **Predictions (before running):**
  1. Gravity-bridge Lean modules (`WeightInertiaUnique`, `TwoRulesGiveSchwarzschild`, `GravityTests`, Batch 21/22/23 walk/bridge modules) explicitly assume or inject `N = α/ω`, `n_p`, or wait rules -> mostly `observer-side reading` (identities conditional on `N(Φ)`/`n_p`) or `mixed`.
  2. Nights 21–23 records (`CRY-1388`, `CRY-1429`, `CRY-1448`, `CRY-1449`, `CRY-1455`, plus gravity spine sections) document the failure of whole-tick/wait clocks and join-only coins -> `mixed`.
- **Results (verified read-only scan):** `A2 scan ok: lean=53, spine=16, reg=119` (`sims/batch24/A2_ClocksInTheStep/out.txt`).
  - Lean: `TwoRulesGiveSchwarzschild.lean` and its 40+ dependent bridge files (`GravityPremisesOnTheTower`, `WalkMovesByTowerH`, `Batch5/RulerClockFromTwoRules`, `Batch20/TheTwoRulesOnTheHinge`, `Batch21/TheTwoRulesAreAtAPoint`, `Batch14–16` `VeryDarkBridge`, `TopDown/Body/WeightInertiaUnique`, `TopDown/Chi/PairHop`, `TopDown/Einstein/FresnelDragging`).
  - Spine/paper: `spine/_gravity-the-two-counts-as-clock-and-ruler.md`, `bridges-to-gravity.md`, `schwarzschild.md`, `tests-of-gravity.md`, `the-hinge.md`, `newtons-force.md`, `dark-holes.md`, `predictions-conditional.md`, `what-the-stretch-is-not.md`, `charged-body.md`, `paper/spine.tex`.
  - Nights 16–23 records: `CRY-637`–`CRY-649`, `CRY-660`–`CRY-662`, `CRY-738`, `CRY-825`, `CRY-828`, `CRY-1250`, `CRY-1388`, `CRY-1429`, `CRY-1448`, `CRY-1449`, `CRY-1455` (see lines 121+ of `out.txt`).
- **Slips & limits:** Read-only scan only; ZERO audited files were edited.
