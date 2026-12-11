# A1: Ticks At Twelve — Read-only Audit (Mixed sides)

- **Searched first:** `registry.py find "tick at E12"`, `"clock rule"`; `seen.py "tick at E12"`, `"clock rule"`.
- **Tested (read-only scan — ZERO modifications to audited files):**
  Scan `registry/`, `spine/`, `Physics/` for records, spine sections, and Lean files where a tick is applied on `E12`'s links:
  - `T_j alpha = W alpha + ... n_j`, `E(n_j, ...)`, `'the tick at E12'`, `'the tick in E12'`, `'the day is a shear'` on `E8 + links`, `'tick's shear X'`, `TwelveTurn`, `C_12`, `K T_1`.
  Classify each hit against the strict split ("ticks only below the hinge; above it, clocks"):
  - `machine-side statement inside it` (what holds in `E8` or algebraic form algebra alone)
  - `observer-side reading` (how link vectors / clocks / shifts are read)
  - `mixed` (both E8 tick and E12 link dynamics in one claim/theorem).
- **Predictions (before running):**
  1. Lean files: `Batch11/FourTicksOnTheRoots.lean`, `Physics/Stack/TicksShear.lean`, `Physics/Counts/HalfInTheTick.lean` (parts on `T_1`/`E12`), `Physics/SpaceTime/FourNullLinks.lean`? (`FourNullLinks` is E12 complement algebra — observer-side/algebraic; `FourTicksOnTheRoots` is explicitly `T_j alpha = W alpha + <W alpha, theta> n_j` — `mixed`!).
  2. Registry & spine: `CRY-552`, `CRY-972`, `CRY-1010`, `CRY-1022`, `CRY-1057`, `CRY-1413`, `CRY-1462`, plus `spine/chapters/` or `paper/spine.tex` section on `The turn above E8`.
- **Results (verified read-only scan):** `A1 scan ok: lean=16, spine=8, reg=50` (`sims/batch24/A1_TicksAtTwelve/out.txt`).
  - Core E12-tick Lean modules directly affected: `Batch11/FourTicksOnTheRoots.lean`, `Batch11/LinksSymmetryPermutesTicks.lean`, `Batch11/NoTickTreatsLinksAlike.lean`, `Batch11/TheDayIsAShear.lean`, `Batch11/TheCoins.lean`, `Batch12/ShearsAboutALink.lean`, `Batch17/TheTicksShear.lean`, `Batch18/TheUniversalSecondOrder.lean`, `Batch8/TickOnTheLinks.lean`, plus `Batch17/TheStretchIsNull.lean` (`link_part_geometric_12`) and `Batch4/E10E15CyclotomicSubspaces.lean`.
  - Spine files: `spine/turn-above-e8.md`, `spine/stretch-above-the-stack.md`, `spine/row-of-seven.md`, `spine/eight-links.md`, `paper/spine.tex`.
  - Registry records include `CRY-552`, `CRY-972`, `CRY-987`, `CRY-1010`, `CRY-1022`, `CRY-1025`, `CRY-1027`, `CRY-1029`, `CRY-1057`–`CRY-1061`, `CRY-1065`, `CRY-1069`, `CRY-1239`, `CRY-1242`, `CRY-1251`, `CRY-1413`, `CRY-1416`, `CRY-1462`.
- **Slips & limits:** Scan pattern also matched `T_1` / `12`-substrings in `TheOneHundredAndTwenty.lean` (false positive), `MaxwellsDemonAndTolman.lean`, `FourthIsThree.lean`, and `PutInReductionsPart3`, which are excluded by manual classification in note `A1`. ZERO files outside `Batch24` were modified.
