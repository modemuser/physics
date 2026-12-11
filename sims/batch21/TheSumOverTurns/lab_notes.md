# T3 `TheSumOverTurns`: Lab Notes

**New relative to:** `T1 TheMachinesState`, `M1 TheSeriesTurnsAtNine`, `M3 TheCoilIsTheStack`, `EmptyTicksOfARing.lean`.
**Spine section:** `The temperature: sum over imaginary turns vs stack projection`.

## Predictions (Written Before Running)
1. **Part (a) — Sum over imaginary-time shifts (`8 pi i M = 2 pi i / kappa`):**
   - Computing the zero-temperature flat-chart propagator $G_0$ (`T=0`) and summing over shifts $\tau \mapsto \tau + i n \beta$ ($\beta = 8\pi M = 2\pi/\kappa$) with alternating fermion signs $(-1)^n$:
     $$\sum_{n \in \mathbb{Z}} (-1)^n \frac{1}{2\pi i\, (\tau + i n \beta - i\epsilon)} = \frac{1}{2 i \beta \sinh(\pi(\tau - i\epsilon)/\beta)},$$
     matches the T1 boosted observer's thermal correlation function (`G_exact_KMS`) across `L = 400, 800, 1600` (with error shrinking cleanly with $L$ / $n_{\max}$, vs unshifted `n=0` zero-$T$ control and vs exact-thermal lattice `G_ctrl` on `H_R`!).
   - Also check the **Rindler discrete-eigenmode Matsubara sum** directly on the finite lattice `H_R` of size `L = 400, 800, 1600`: summing zero-$T$ particle+hole Matsubara exponentials in Euclidean time $s \in (0, \beta)$ over $n$ reproduces `occ_ctrl = 1/(e^{beta E} + 1)` to truncation accuracy $e^{-N_{\text{wrap}} \beta E_{\min}}$.
2. **Part (b) — Projection `(root, level) -> root` on the E9 stack (`T9`, day period `30`):**
   - Building exact `T9` over the 240 E8 roots + integer level coordinate (`m`), a pure state on `(root, level)` (such as a wavepacket evolving over `D` days = `30 * D` ticks on a ring):
     - For any **closed loop** (`28` roots, `<T, α> = 0`), $T_9^{30} = I$ keeps levels bounded with exact **period 30**, so projecting over levels can retain partial/full coherence (rank `< ring_len`).
     - For any **open coil** (`212` roots, `<T, α> ≠ 0`), `(T9^30 - 1)^2 = 0` shifts level linearly every 30-tick day (`m -> m + d * Δm`). Tracing out the level register (`rho_E8 = Tr_level(|Psi><Psi|)`) leaves a **mixed** state on E8 whose weights follow the ring visitation profile (`1/L_ring` for a uniform day-packet, exact **period 30** in the 30-tick return time), and **NO intrinsic thermal/Boltzmann factor**: an intrinsic sharp `(root, level)` walk produces uniform/non-thermal weights unless a decaying level profile $e^{-\gamma m}$ is put into the input state.

## Actual Outcomes (Plain Report)
- **T3(a) Imaginary-time image sum (`beta = 8 pi M = 2 pi / kappa`, `kappa = 0.08`):**
  - Flat-chart `|G_img - G_ctrl|`: `5.295e-16` (`L=400`), `6.023e-16` (`800`), `1.697e-12` (`1600`) (vs unshifted zero-$T$ `2.695e-2 .. 2.959e-2`).
  - Rindler near-horizon `|G_ctrl - G_img|` (`4.95e-15`, `1.63e-15`, `1.63e-15`) and T1 two-sided vacuum `|G_T1 - G_img|` converges smoothly with size: `1.287e-2` (`400`) -> `9.646e-3` (`800`) -> `5.556e-3` (`1600`), while zero-$T$ Boulware stays flat at `1.362e-2 -> 1.352e-2 -> 1.350e-2`.
- **T3(b) E9 stack `(root, level) -> E8` projection:**
  - Closed loop (zero net shift over 30-tick day): `rank = 7`, `purity = 0.1556`, `S = 1.8989`, `w_max/w_min = 3.000` identically at 1 day (`30` ticks) and 3 days (`90` ticks) — exact **day period 30**.
  - Open coil (non-zero level drift): `lvls` grows monotonically (`7 -> 9 -> 12` over 1, 3, 6 days) and `w_max/w_min` widens (`3.0 -> 31.8 -> 70.5`, `purity 0.156 -> 0.270 -> 0.433`) via level-orthogonal decoherence — **mixed, periodic on closed cycles at 30, and non-thermal** (no intrinsic Boltzmann temperature).
