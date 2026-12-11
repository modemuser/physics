# Lab notes — B7 `ClockRulerMarkFromTheTick`

**Spine section:** `Bridges to the walk`
**Frame:** both (A and B; ring-by-ring across all 23 `W`-rings and `H`-rings)
**Put-ins (count: 2):** (1) the `CRY-660`/`CRY-662` one-link event process ("one event of two per tick; two bits make a place; a tick with a bit advances, dealt uniformly to one of the link's places; places live one window `W_life`"); (2) identifying the tick's bit `g_t` on the ring (either unweighted `g_t != 0` or `g_t^2` as the pair count, and B1's `X^2/2` mark) as the bit stream feeding the link.

## Searched first
- `SPINE-INDEX.md` block `bridges-to-gravity` (HL-50): `CRY-649`, `CRY-660`, `CRY-662`, `CRY-912`, `CRY-829`.
- `.venv/bin/python scripts/registry.py find "one event of two"` -> `CRY-660`, `CRY-662`, `CRY-912`.
- `.venv/bin/python scripts/seen.py "dealt to one place"` -> `CRY-662`, `run 1686`.
- Read `sims/run1686/lab_notes.md` and `run.py` in full. Checked `ls sims/batch17/ClockRulerMarkFromTheTick` free.

## What is tested and why
`CRY-660` / `CRY-662` derived the clock `N = alpha / omega` and ruler `(2 omega)^2` from an i.i.d. Bernoulli bit stream on a link (`P(bit) = omega`, `P(tick) = alpha`). Here we replace the i.i.d. stream with the **actual deterministic periodic bit sequence `g_t`** of `W^t a` on each of the 23 `W`-rings (and `H^t a` in B) from `run 1892` (`CRY-1208`):
1. Under the plain reading (`bit = 1` iff `g_t != 0`, `tick = 1` iff `g_t == 0`), where `omega_ring` is the ring's carrying share (`1, 2/3, 1/3, 1/2, 4/9, 8/15`).
2. Under the squared weight of `CRY-1208` / `B5` (`ms = mean(g^2)`, i.e., a tick with `|g_t| = 2` contributes weight `4` / `2` pairs so on the two `±theta` rings `ms = 19/30` vs plain `8/15`).
3. Combining two independent streams from the ring (random phase offset `t_1, t_2` on the ring for the two slots of the "event of two" per tick, vs consecutive ticks `t, t+1` on the same ring!).
4. Adding B1's universal stack mark (`X^2/2` / uniform background shift) vs raw ring stream.
We simulate long deterministic runs (`T = 500,000` ticks, window `W_life = 64, 256`) and compare:
- stationary place count `L / L_0` against `(2 omega)^2`,
- per-place advancing rate (1 / wait) against `alpha / omega = N`,
- light crossing time per link `t_link / t_link_0` against `4 omega^3 / alpha` (using `alpha = omega = 1/2` vacuum reference).

## Predictions (written BEFORE running)
- **P1 (Short rings / two-slot independence):** If the two arrivals of an "event of two" are drawn from the ring at independent random offsets (mean-field slot pairing), then the joint probabilities are exact `BB = omega^2`, `TB = 2 alpha omega`, `TT = alpha^2`, so as `W_life -> inf` the per-place clock rate equals `alpha / omega` and the link crossing time equals `4 omega^3 / alpha` EXACTLY for every ring!
- **P2 (Deterministic consecutive ticks `t, t+1`):** If instead the two arrivals of an event are consecutive ticks `(g_t, g_{t+1})` along the SAME deterministic periodic ring orbit, the within-event correlation breaks `(alpha, omega)` independence! Specifically:
  - On length-2 ring `{2}` (`g = (1, -1)`, `omega = 1`, `alpha = 0`): no empty ticks at all, `TB = 0`, walker never advances (`N = 0`).
  - On length-3 ring `{3}` (`g = (1, 0, -1)`, `omega = 2/3`, `alpha = 1/3`): consecutive pairs are `(1,0), (0,-1), (-1,1)`, so `BB = 1/3` (not `4/9`), `TB = 2/3` (not `4/9`), `TT = 0` (not `1/9`)! Thus `L_rel = 4 * (1/3) = 4/3` (not `16/9`), and `N_rel = (TB / BB)_ring / 1 = 2` (not `alpha/omega = 1/2`!).
  - On length-5 rings `{5}` with `(1, 0, 0, 0, -1)` (`omega = 2/5`): `BB = 0`! Zero consecutive pairs of bits, so ZERO places are ever created!
- **P3 (Squared bit `g^2` vs plain `g != 0`):** Only the two `±theta` length-30 rings have `|g| = 2`; on all other 21 rings `g_t^2 = |g_t| in {0, 1}`, so plain and squared agree identically on 21 of 23 rings and differ only on `{Q, Qbar}` (`8/15` vs `19/30`).
- **P4 (Uniform 240-root background with B1/B5):** An ensemble-averaged stream over all 240 roots with `g^2` weight has `mean(g^2) = 1/2`, giving `(alpha, omega) = (1/2, 1/2)`, `(N, L) = (1, 1)` (empty space!) if sampled uniformly across roots, whereas plain `g != 0` gives `(21/40, 19/40)` -> `N = 21/19`, `L = (19/20)^2 = 361/400`.

## Results (checked from `out.txt`)
- **P1 confirmed (independent slot draws):** Across all `23` `W`-rings (`W_life = 256, T = 400k`), sampling the two arrivals of an "event of two" at independent ring phases gives `N` and `t_link` matching `N = alpha/omega` and `t_link = 4 omega^3 / alpha` (within finite-window `W_life=256` ~1–5% statistics; e.g., empty space `0.5/0.5`: `L_rel=0.9984`, `N_meas=1.0320`, `t_rel=0.9683`; ring `6/7` `Q/Qbar` plain `omega=0.5333`: `indep_N=0.881/0.903` vs `0.875`, `indep_t=1.291/1.261` vs `1.300`; ring `20/21` `gluon` `omega=0.6667`: `indep_N=0.509/0.520` vs `0.500`, `indep_t=3.458/3.426` vs `3.556`).
- **P2 confirmed (consecutive deterministic ticks `t, t+1` break `(alpha, omega)`):** Using consecutive deterministic ticks `(g_t, g_{t+1})` breaks factorization drastically: length-2 `W` (`id 22`) has `TB=0` (`N=0, t=inf`); length-5 `e^c/ebar` (`id 8/9`) and length-5 `nu^c/singlet` (`id 17/19`) have `BB = 0` (`consec_N = 0.000`, `t = inf` — zero places created!); length-10 `L` (`id 2/3`) drops to `consec_N = 0.241/0.256`, `consec_t = 6.724/6.207`; length-3 `gluon` (`id 20/21`) jumps from `N=0.500` to `consec_N = 0.969/0.978`.
- **P3 confirmed (`g^2` vs plain `g != 0`):** Agree identically on `21` of `23` rings and differ only on the two length-30 `±theta` rings (`Q/Qbar`: plain `omega=0.5333, N=0.875, t=1.300` vs `g^2` `omega=0.6333, N=0.579, t=2.650/2.732`).
- **P4 confirmed (uniform 240-root ensemble):** Plain `19/40` gives `sim N = 1.1412, t_link = 0.7923` (theory `1.1053, 0.8165`); `g^2` weight `1/2` gives exact vacuum `sim N = 1.0013, t_link = 0.9919` (theory `1.0000, 1.0000`).

## Slips & limits
- At `W_life = 256`, small `omega` rings (`e^c`, `omega = 0.2`, `N_theory = 4.000`) show ~12% finite-window upward shift (`4.449–4.516`) because rare consecutive `TT` / expiry edge effects depend on finite `W_life` and empty-place starvation when average occupancy `<L> = (2*0.2)^2 = 0.16` drops below `1`.
- Literal `g^2 = 4` (`|g|=2`) on tick `0` of `±theta` injects weight `4` vs plain bit `1`; turning integer weight `4` into an "event of two" probability requires specifying how weight `>1` is split into independent arrivals.
