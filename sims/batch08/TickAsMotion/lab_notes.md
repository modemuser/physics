# C2 TickAsMotion: the affine Coxeter tick as motion across all 256 orders

Exploration; a lead, not a result. Exact integer / rational arithmetic (`sympy`, `fractions`, `numpy`); not Lean.

## Searched first
- `.venv/bin/python scripts/registry.py find tick drift eigenvalues 256 orders link 1` and `seen.py`: 137 records (`CRY-682`, `BOT-149`, `BOT-185`), 4 lines (`CRY-953`).
- `.venv/bin/python scripts/registry.py find Jordan block 13 values of b electron orbit` and `seen.py`: 330 records (`CRY-291`, `CRY-332`, `CRY-202`), 0 lines.
- Read `CRY-956`, `CRY-961`, `CRY-966`, `CRY-967`, `CRY-968`.
- Free check: `ls sims/batch8/TickAsMotion notes/batch8/TickAsMotion.md` — both free.

## Put-ins (count: 3)
1. E12 Cartan matrix and Bourbaki node order (`tower/e8.py`, `FourNullLinks`).
2. Definition of the tick as one product of the nine affine reflections `s_1..s_9` (256 acyclic orientations, project order `c = s_9 s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4`).
3. Electron root label `e_L[1]` (`CRY-213`).

## Tested
- **(a) Drift along link 1 over a day**: compute `c^30(α + m n_1)` and `f = ⟨α, b⟩ ∈ {-6..+6}` (`f/30 ∈ {-1/5..+1/5}`), compare the 13 values and their histogram `(5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5)` against the walk's bands/velocities (`0, ±1/3, ±1/2, ±1`, etc.) and interpret in momentum vs position readings.
- **(b) Off link 1**: compute exact `c^k(e_L[1] + x)` (`k = 0..30`) for `x = 0, n_1, n_2, n_3, n_4, n_1 + n_2, n_2 - n_3`; verify real-root preservation, track label norm `|λ_k|²` and link coordinates `a_k`, and derive the closed form at `k = 30` across all 256 orders.
- **(c) Displaced / propagating eigenstates of `c` alone**:
  1. On `E12 ⊗ C`: compute the exact Jordan form of `c` for all 256 orientations (check Jordan block of size `2` on `span(b, n_1)`).
  2. On link 1 (`C[E8 + Z n_1]`): construct explicit Floquet/Bloch displaced states `|ψ_{O, q}⟩` on each of the 23 `W`-orbits `O` (lengths `p ∈ {2, 3, 5, 6, 10, 15, 30}`) and check `c |ψ⟩ = e^{i q f p/30} |ψ⟩` (with `q` the Bloch wavenumber along `n_1`) vs pure finite-set eigenstates (`q = 0` or `f = 0`).
  3. Off link 1 (`a_2, a_3, a_4` nonzero): test whether ANY finite invariant set of `c` exists with `(a_2, a_3, a_4) != (0, 0, 0)` across all 256 orders!

## Predictions (written BEFORE computing)
- **P1 (0.99)**: Along link 1, `c^30(α + m n_1) = α + (m + f) n_1` (or `m - f` depending on `b` vs `-b` sign: check! Earlier `c^30(n_1) = n_1` and `c^30(e) = e - <e, b> n_1` because `delta_1 = -n_1` and `c^30(x) = x + <x, -b> delta_1 - ... = x + <x, b> n_1`! Let's check!), so `m -> m + f` with `f = <α, b> ∈ {-6..+6}` and drift `f/30 ∈ {-1/5, -1/6, ..., +1/5}` frames/tick. In the momentum reading, `α + m n_1` is at fixed momentum `m n_1` after 30 ticks EXCEPT `m` shifts by `f`: wait — shifting null momentum `m n_1 -> (m + f) n_1` changes energy `E = 3 m` by `3 f` while keeping `m^2 = 0` (`p^2 = 0`), i.e. a **redshift/boost (chirped frequency shift along link 1)**, NOT a force accelerating a massive particle off-axis! In the position reading, it is a 1D chiral drift at speed `f/30 <= 1/5` along link 1 alone. Nothing in the walk (`±1`, `cos ω = cos m cos φ`, `v_g` continuous in `[-1, 1]`) has the 13 discrete drift rates `{-6..6}/30`.
- **P2 (0.95)**: Off link 1, for `x = m n_j` (`j ∈ {2, 3, 4}`), `c^k(e_L[1] + m n_j)` stays a real root for EVERY `k`, its link coordinates grow quadratically along `n_1` (`a_1 ~ k^2` because `c^30(n_j) = n_j + b + 15 n_1` and `c(b) = b + n_1`!) while `(a_2, a_3, a_4)` stay constant `= (m_2, m_3, m_4)` for ALL `k` (`s_1..s_9` fix `a_2, a_3, a_4`!)! Wait: `b` lies in `E8`, so `c^30(α + m n_j) = (α + m b) + m n_j + (15 m + <α, b> + ...) n_1` — wait: **`α + m b` has squared norm `2 + 30 m^2 + 2 m <α, b>`**! So for `m ≠ 0` off link 1, **after a day the label is NO LONGER an E8 root** (`|λ_{30}|^2 = 2 + 30 m^2 + 2 m f >= 20`) and the place sits on TWO links (`m n_j + a_1 n_1`), matching `a b = k - 1` (`m · a_1 = (|λ|^2 - 2)/2`)!
- **P3 (0.95)**: In `E12 ⊗ C`, `c` has a **`2 × 2` Jordan block** at eigenvalue `1` on `span(b, n_1)` (`c(b) = b + n_1`, `c(n_1) = n_1`), geometric multiplicity `4` (`n_1`, plus `3` vectors of `E12/E9`), algebraic multiplicity `5` — true in ALL 256 orientations!
- **P4 (0.95)**: On `C[E8 + Z n_1]` (link 1 only), EVERY `W`-orbit of length `p` with `f != 0` (`16` of the `23` orbits — `212` roots; the remaining `7` orbits have `f = 0`, `28` roots!) has `c^p(α + m n_1) = α + (m + f p / 30) n_1`, so a plane wave `|ψ_k⟩ = ∑_m e^{-i k m} |α + m n_1⟩` evolved round its `p`-tick cycle is a **Floquet eigenstate displaced by `Δm = f p / 30` frames per `p` ticks** (speed `f/30` frames/tick along `n_1`, identically in ALL 256 orders!). By contrast, NO finite invariant subset of roots exists with `(a_2, a_3, a_4) != (0, 0, 0)` because `a_1` grows without bound (`c^{30 M}(n_j) = n_j + M b + 15 M^2 n_1`!), in ALL 256 orders!

## Results (exact integer / rational arithmetic; `run.py` -> `output.txt`, `results.json`)
1. **(a) Link 1 drift**: `c^30(α + m n_1) = α + (m + ⟨α, b⟩) n_1` verified on all 240 roots. `f = ⟨α, b⟩` takes the 13 values `-6..+6` (`f/30 ∈ [-1/5, +1/5]`) with counts `(5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5)`. Under the momentum reading, `α + m n_1 -> α + (m + f) n_1` rescales null momentum along link 1 (a chirp/redshift keeping `m^2 = 0`), whereas under the position reading it is a 1D drift along link 1. Nothing in the walk has these 13 discrete drift rates.
2. **(b) Off link 1 (`e_L[1] + x`, `<e_L[1], b> = +6`)**:
   - Every iterate `c^k(e_L[1] + x)` stays a real root when `e_L[1] + x` is real; `(a_2, a_3, a_4)` stay constant at every tick `k = 0..30`, while `c^{30}(α + ∑ a_j n_j) = (α + T_{off} b) + (a_1 + ⟨α, b⟩ + 15 T_{off}) n_1 + a_2 n_2 + a_3 n_3 + a_4 n_4` (`T_{off} = a_2 + a_3 + a_4`).
   - Thus for `x = n_2, n_3, n_4` (`T_{off} = 1`), after 30 ticks `|λ_{30}|^2 = 44` and `a = (21, 1, 0, 0)` (etc.): the label grows out of E8 (`2 + 30 T_{off}^2 M^2 + 2 T_{off} M f`) and `a_1` grows quadratically (`15 T_{off} M^2`).
3. **(c) Jordan form, eigenstates, and all 256 orientations**:
   - **Jordan form of `c` on `E12 ⊗ C`**: `c` has a **`3 × 3` Jordan block** at eigenvalue `1` (`(c - 1) v_3 = b`, `(c - 1) b = n_1`, `(c - 1) n_1 = 0`), two `1 × 1` blocks at `1` (`n_2 - n_3, n_3 - n_4`), and simple eigenvalues `-1`, `e^{±2πi/3}`, `e^{±2πi/5}`, `e^{±4πi/5}` (verified `dim ker(c - 1)^k = 3, 4, 5` for `k = 1, 2, 3` in ALL `256/256` orientations!).
   - **Displaced Floquet states on link 1**: in ALL `256/256` orientations, `W'` has the same `23` cycles (`2, 3, 5, 6, 10, 15, 30`), giving explicit Floquet states `|ψ_{O, k}⟩` along `n_1` moving at exact velocity `f/30` frames/tick (for `e_L[1]`, `p = 5` in `128/256` orders including the project order where `f = 6` returns at tick `5` shifted by `+1 n_1` since `6 * 5 / 30 = 1`, and `p = 10` in the other `128/256` orders).
   - **Off link 1**: any `T_{off} != 0` drifts quadratically without bound; any `T_{off} = 0` with `(a_2, a_3, a_4) != 0` has `⟨x, x⟩ ≥ 2`, so the only real roots are the `6` steps `n_i - n_j` (`i, j ∈ {2,3,4}`), which are **fixed pointwise** (`c'(v) = v` in `256/256` orders), NOT displaced! (`m n_1 + (n_2 - n_3)` for `m != 0` is never a root.)

## Predictions scored
- **P1 HELD**: `c^30(α + m n_1) = α + (m + f) n_1`, `13` values `-6..6` (`±1/5` max drift).
- **P2 HELD**: real roots stay real, `a_2..a_4` constant, `|λ_{30}|^2 = 44`, `a_1 = 21` for `e_L[1] + n_2`.
- **P3 PARTIALLY FAILED (sharpened!)**: predicted a `2 × 2` Jordan block on `span(b, n_1)`; exact Jordan decomposition revealed a **`3 × 3` Jordan block** (`(c' - 1) v_3 = b'`, `(c' - 1) b' = n_1`, `(c' - 1) n_1 = 0`) in ALL `256/256` orientations!
- **P4 HELD (sharpened)**: Floquet states on link 1 (`256/256`); off link 1, `T_{off} != 0` escapes without bound and `T_{off} = 0` gives only the `6` steps `n_i - n_j` (`i, j ∈ {2, 3, 4}`), which are strictly stationary (`c'(v) = v`, `256/256`), never displaced.

## Slips and limits
- Slip in `P3`: underestimated the Jordan block size (`2` vs exact `3`).
- Also note: `run.py` checked `m ∈ {-2, -1, 0, 1, 2}` for `m n_1 + (n_2 - n_3)` (`real` only at `m = 0`), while `⟨x, x⟩ = 2` proves `|α|^2 = 0` algebraically for all `m ∈ Z`.

