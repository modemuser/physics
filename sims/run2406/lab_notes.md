# Run 2406: the screen at tick level, E12's two views, and a C4 at every point (13 Dec 2026)

## Searched first

Ran `python3 scripts/registry.py find` and `python3 scripts/seen.py` with two keyword sets each:
1. `sliding window tick level` / `sliding window tick`
2. `two views unseen direction` / `unseen direction C4`

Earlier records found and what is new relative to them:
- `CRY-1550` (computed): over four frames at day level `(f(C4^i r))_{i=0..3}`, the 240 roots sort into 38 at rest, 2 zero, 144 time-like, 56 space-like, and 0 light-like.
- `CRY-1564` (run 1941, computed): tick-level parallel path `V_t = sum_i g_t(C4^i alpha) n_i` over the 240 roots x 30 ticks (7200 steps): 3596 time-like, 1280 null (exactly the ticks with one active link `(0,0,0,+-1)`), 1020 space-like, 1304 zero; 0/240 roots pure light; matter roots have 3 space-like steps of type `(-1,0,0,1)` per day. What is new here: putting this tick-level window into `physics.modem.screen`, checking agreement with day-level `frames=4` on all day-level bodies, and running the census by `physics.particles.particle(r).name`, hydrogen, deuteron, helium-4, bare proton, and bare neutron.
- `CRY-1602` (Lean proven): `vLink (C4 r) = linkTurnInv (vLink r)` on E12's links.
- `CRY-NEW-188`, `CRY-NEW-189`, `CRY-NEW-190` (runs 2399, 2405): `arrives_as(v, frames=4)` reads the day sums over four frames (`frames=1` reads `pi5`, the charge image). Hydrogen as one root (`p(k)+e(l)`, `|k & l|=1`) is a body in 36 of 60 placements (18 forward, 18 backward), space in 18, nothing in 6; deuteron is a body in all 30 placements.
- `CRY-NEW-191` (run 2405): `screen.two_views()` compares `pi5` (light view) and `v -> (f(C4^i v))_i` (body view): rank 4 each, rank 7 together, sharing hypercharge `Y`, with one unseen direction (0 on force carriers, `-1, 0, +1` inside matter multiplets, `-2..2` on the 20 ring roots). Open: what the unseen direction is among known gradings/charges, and whether tick-level views change the ranks.
- `CRY-975`, `CRY-978`, `CRY-981`, `CRY-1548`: Reading A (tick's frame, `particles.CSB5` ring of five) vs Reading B (old labels, `COPYLAB` blocks of the joint / `A3` of `a_7, a_8, -theta`), plus `particles.b_minus_l` (`CRY-NEW-50`).
- `CRY-NEW-192`, `CRY-NEW-193` (run 2405): one E8 field at every point of the 3+1 net and `physics.spacetime.dictionary` mapping the 12 carriers `tau_j - tau_k` onto the 12 space steps `n_(5-j) - n_(5-k)`.

Free run folder checked: `sims/run2406/` (`run2400`, `run2405`, `run249` exist).

## Tested

1. **Part 1 (Tick-level sliding window in `physics.modem.screen`):**
   - `window(v, t)` = `(g_t(C4^0 v), g_t(C4^1 v), g_t(C4^2 v), g_t(C4^3 v))` for `t = 0..29` using `STANDARD_ORDER` and `C4 = s_0 s_8 s_7`, classified by `<m, m> = -2 sum_{i<j} m_i m_j`.
   - Agreement check against `frames=4` wherever `frames=4` says `"body"` (240 roots, 60 hydrogen, 30 deuterons, helium-4, bare protons/neutrons).
   - Census over the 240 roots by `particles.particle(r).name`, hydrogen (`|k & l| == 1`, `|k & l| == 0`, `k == l`, forward 18 sum), deuteron (`place(k, l)`), helium-4 (pairs of deuterons), bare proton, bare neutron.
2. **Part 2 (`two_views()["unseen"]` and tick-level two views):**
   - Exact rational `sympy` rank comparison of `unseen` against: Reading A ring of five (`CSB5`), Reading B generations (`COPYLAB` / `A3` of `a_7, a_8, -theta`), `B - L` (`particles.b_minus_l` for `k0 = 0..4`), `C4` action / `tick.generations`, and the 20 neutral `ring` roots' inner-product functionals `<., s>`.
   - Exact ranks of `pi5` vs single-tick `window(., t)` (for each `t = 0..29`) and full 30-tick `window_day` stacked.
3. **Part 3 (Exploration — a C4 at every point on a BCC net, one round, no tuning):**
   - On a periodic `L = 8` BCC net (128 sites, 4 tetrahedral links `S2_TAU`, 12 space steps), test two parameter-free site-to-site rules:
     (A) frame-routed / BCC walk transport vs retarded four-link window;
     (B) `CRY-NEW-193` dictionary carrier hop along the 12 space steps `Phi(x) -> W Phi(x) + ...` / carrier root hops, read through `screen.arrives_as`.
   - `probe_net.py` stays in `sims/run2406/` because it is a one-round exploration probe rather than settled package structure (`CONTRIBUTING.md` section 3).

## Predicted (before running)

- **S1:** Light appears at tick level for single roots (null ticks where exactly one link is active, `(0,0,0,+-1)` up to permutation), unlike the day level (`CRY-1550`, 0/240), while 0/240 roots have all nonzero ticks null (0 pure light).
- **S2:** Hydrogen (`p(k)+e(l)` on slots sharing one index, at least on the 36 day-level body placements) and the deuteron (`place(k,l)`, all 30 placements) have `"body"` as their dominant tick-level form (strict majority or plurality of ticks) and agree with day-level `"body"` wherever `frames=4` says `"body"`.
- **S3:** Run 1941's exact totals over `240 * 30 = 7200` root-ticks are reproduced: `3596` body (time-like), `1280` light (null, all single-active-link), `1020` space (space-like), `1304` nothing (zero).
- **P2.1:** `two_views()["unseen"]` lies in the 4D Cartan of Reading A's ring of five (`CSB5`), equals `<., s>` (up to scale) for one specific neutral `ring` root `s` (a difference of two ring places), is distinct from `B - L` for every `k0 = 0..4`, and does not lie in Reading B's `A3` of copies.
- **P2.2:** At tick level, the full 30-tick body window `window_day` spans all 8 dimensions of E8 (rank 8), while at a single tick `t`, `window(., t)` has rank <= 4 and does not in general share hypercharge `Y` (since `Y = -f/6` is a 30-tick day sum).
- **P3.1 (exploration):** Under carrier/link routing on the BCC net, a body pattern (deuteron / hydrogen) spreads across neighbouring sites while staying time-like at occupied sites where multiple links meet, whereas a lonely root (`proton`, `L`, `d^c`, `e^c`) on a single link or along a single carrier reads as light at the frontier; whether the dictionary carrier hop keeps a root's body reading without tuning is open.

## Results (from `sims/run2406/out.txt` and `test_screen.py`)

### Part 1: Tick-level window (`physics.modem.screen`)
- **7200 root-ticks (240 roots x 30 ticks):** `{'body': 3596, 'light': 1280, 'space': 1020, 'nothing': 1304}`. Every one of the 1280 light ticks has single-active-link shape `(0, 0, 0, +-1)` up to permutation; `0/240` roots are pure light. Matches run 1941 (`CRY-1564`) and `spacetime.link_reading` identically.
- **Agreement check vs day-level `frames=4`:** `16` of the `182` day-level `"body"` roots fail strict tick-level plurality because they tie at `body=12, light=12, space=3, nothing=3`. Also, the forward-18 hydrogen sum `(0, -36, -48, -36)` (`day_form='body'`) has `11 body, 19 space` ticks (`space > body`), and `72/300` 4-slot helium-4 pairs (`day_form='body'`) have `space=14 > body=13` (48) or `body=light=12` (24), plus `12` at-rest deuterons have `(6 body, 0 light, 0 space, 24 nothing)`. Per the brief's condition, `arrives_as` therefore keeps `frames=4` as its default and provides the tick-level reading under `frames='ticks'`.
- **Census by `particle(r).name`:**
  - `W` (2): `day=body` 2, `tick=body` 2, `(23, 0, 7, 0)`.
  - `gluon` (6): `day=space` 6, `tick=body` 6 (`(18, 8, 3, 1)` x4, `(20, 0, 6, 4)` x2).
  - `ring` (20): `day={body:12, space:6, nothing:2}`, `tick=body` 20 (mean `body=16.0, light=5.6, space=3.6, nothing=4.8`).
  - `L`/`Lbar` (20 each): `day={body:19, space:1}`, `tick={body:17, mixed:2, space:1}` (mean `14.6, 6.4, 4.2, 4.8`).
  - `e`/`e^c` (5 each): `day=body` 5, `tick={body:3, mixed:2}` (`(6,0,0,24)` x2, `(12,12,3,3)` x2, `(16,0,6,8)` x1).
  - `Q`/`Qbar` (30 each): `day={body:17, space:13}`, `tick={body:27, space:3}`.
  - `u`/`u^c` (15 each): `day=body` 15, `tick={body:13, mixed:2}`.
  - `d`/`d^c` (30 each): `day={body:22, space:8}`, `tick={body:28, space:2}`.
  - `X` (12): `day=body` 12, `tick={body:8, mixed:4}`.
- **Composite systems:**
  - Hydrogen one-root (`|k & l| == 1`, 60): `day=body` (36) -> `(18,0,6,6)` x12, `(15,10,3,2)` x24 (all 36 `tick='body'`); `day=nothing` (6) -> `(12,0,0,18)` (`tick='body'`); `day=space` (18) -> `(16,8,3,3)` x12, `(20,0,6,4)` x6 (all 18 `tick='body'`). Forward-18 sum: `{'body': 11, 'light': 0, 'space': 19, 'nothing': 0}`.
  - Hydrogen disjoint (`|k & l| == 0`, 30): `day=body` (18) -> `(14,0,14,2)` x8, `(11,0,18,1)` x4, `(23,0,6,1)` x4, `(15,0,15,0)` x2; `day=space` (12) -> `(23,3,3,1)` x8, `(24,0,6,0)` x4.
  - Hydrogen same-slot (`k = l`, 10): all `(0,0,0,30)`.
  - Deuteron (30): at-rest `(6,0,0,24)` x12, tied `(12,12,3,3)` x12, moving `(16,0,6,8)` x6; all-30 sum `{'body': 17, 'light': 0, 'space': 13, 'nothing': 0}`.
  - Helium-4 (300 4-slot deuteron pairs): `(16,9,3,2)` x96, `(18,0,6,6)` x48, `(13,0,14,3)` x48, `(6,0,0,24)` x24, `(12,0,0,18)` x24, `(12,12,3,3)` x24, `(15,0,13,2)` x24, `(16,0,6,8)` x12.
  - Bare proton (10): all `day=body` (`(15,10,3,2)` x4, `(12,12,3,3)` x2, `(15,0,0,15)` x2, `(16,0,7,7)` x1, `(23,0,3,4)` x1).
  - Bare neutron (10): 9 `day=body` (`(15,10,3,2)` x4, `(14,12,3,1)` x2, `(18,0,6,6)` x2, `(15,0,0,15)` x1), 1 `day=space` `(0,0,26,4)`.

### Part 2: Unseen direction & tick-level two views
- `two_views()["unseen"]` is `<., s>` for `s = (0, 1, 1, 1, 1, 0, 0, 0)` (norm^2 = 2), the unique `C4`-fixed pair `+-s` among the 20 neutral `ring` roots (`places = (1, 2)`, `ring = (0, -1, 1, 0, 0)`).
- Exact rank-1 matches: `ring[2] - ring[1]` in Reading A (`CSB5`), `(B - L)(1) - (B - L)(2)` (`particles.b_minus_l`).
- Reading B: orthogonal to `A3` of copies (`a_7, a_8, -theta`, rank 3 -> 4), independent of copy (`rank 2` on 128 matter roots; takes `{-1: 4, 0: 8, 1: 4}` on every copy `1..4, -1..-4`).
- Tick-level two views (`two_views_at_tick(t)`): `rank_light = 4`, `rank_body_tick` in `{1, 2, 3, 4}`, `rank_both` in `{5, 6, 7, 8}` (full rank 8 at 8 ticks: `t = 1, 6, 7, 12, 16, 21, 22, 27`), `shares_Y = False` for all `t = 0..29`. Cumulative rank of `[P4_0..P4_t]` is `[3, 4, 5, 6, 7, 8, ...]` (reaches full E8 rank 8 by `t = 5`).

### Part 3: BCC net exploration (`sims/run2406/probe_net.py`, one round, no tuning)
- **Probe A1 (retarded 4-link window from local `W` source):** strictly `'light'` or `'nothing'` at all 4 neighbours over all 30 ticks (`30/90` for `deuteron_rest`, `28/92` for `deuteron_move`, `62/58` for `hydrogen_fwd`, `48/72` for `proton`/`electron`, `58/62` for `neutrino_Lbar`, `66/54` for `quark_dc`).
- **Probe A2 (link-routed `C4` frames with `S4 = J/2 - I4`):** step 1 frontier is 1-link `'light'` (`4/4` deuterons/proton; `3 light + 1 nothing` hydrogen); step 2 interior overlaps read `'body'` (`4 light, 6 body` for deuterons/proton; `6 light, 3 body, 1 nothing` hydrogen); by step 4 (29 sites), `S4` sign flips make most sites `'space'` (`24/29`, `23/29`, `17/29`).
- **Probe B (`CRY-NEW-192`/`193` dictionary carrier field step):** deuterons (`1->4->6` and `4->4->13`), proton (`4->7->15`), neutrino (`4->7->16`), electron (`4->7->15`) stay `100%` `day_form='body'` over steps 1..3 while 1-frame `pi5` splits frontier sites into `'light'` and `'body'`; `hydrogen_fwd` is `5/5` body at step 1, `6` body + `1` space at step 2, `21/21` body at step 3; `quark_dc` starts `6/6` space at step 1 and mixes (`15` body, `10` space) by step 3.

## Slips and failed predictions
- **S1 confirmed:** Light ticks (`1280` single-active-link `(0,0,0,+-1)`) appear for single roots while `0/240` are pure light.
- **S2 partially failed:** Moving deuterons tie (`12 body, 12 light`), at-rest deuterons have `6 body, 24 nothing`, the forward-18 hydrogen sum has `19 space, 11 body`, and `72/300` 4-slot He-4 pairs have `space > body` or `body == light`. Only the 36 one-root hydrogen day-bodies all have `body` as strict tick-level plurality. Consequently `frames=4` remains the default of `arrives_as`.
- **S3 confirmed:** Run 1941's exact counts `(3596, 1280, 1020, 1304)` reproduced identically.
- **P2.1 & P2.2 confirmed:** `unseen` is `+-s = +-(0,1,1,1,1,0,0,0)` in `CSB5` (`ring[2] - ring[1]`) and `(B-L)(1) - (B-L)(2)`, outside Reading B's `A3`; single ticks never share `Y`, and 6 stacked ticks span all of E8.
- **P3.1 mixed (exploration):** Retarded local windows and step-1 frontiers read as light; however, `S4` walk scattering flips most sites space-like by step 4, while the dictionary carrier bracket step preserves `day_form='body'` on nucleons/leptons/deuterons without tuning.

## Limits
- Part 1 uses `STANDARD_ORDER` and restarts `W^t` (`t=0..29`) in parallel across the four `C4` frames, matching run 1941.
- Part 3 is a single-round, un-tuned probe (`L=8`, `T<=4`); Probe B collapses each site's Lie-algebra sum linearly to an 8-vector before calling `arrives_as`.
