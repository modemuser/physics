# Run 2406 Report (records renumbered CRY-NEW-200 to 202 on merge; 194 to 196 were taken): The screen at tick level, E12's two views, and a C4 at every point

Branch: `screen` (from `cloud` at `3781b570`).  
Package changes: `src/python/physics/modem/screen.py`, `src/python/physics/tests/test_screen.py`.  
Run folder: `sims/run2406/lab_notes.md`, `sims/run2406/out.txt`, `sims/run2406/probe_net.py`.  
Records added: `CRY-NEW-200`, `CRY-NEW-201`, `CRY-NEW-202` in `registry/results/crystal.jsonl` (and regenerated `docs/MAP.md`, `docs/SPINE-INDEX.md`).

---

## Part 1: The screen at tick level, and why `frames=4` stays the default

1. **Tick-level sliding window (`screen.window`, `screen.window_day`, `screen.arrives_as(..., frames="ticks")`)**:
   - `window(v, t)` computes `(g_t(C4^0 v), g_t(C4^1 v), g_t(C4^2 v), g_t(C4^3 v))` with `g_t(x) = <W^t x, theta>` (`t mod 30`, `STANDARD_ORDER`, `C4 = s_0 s_8 s_7`). This reproduces run 1941 (`CRY-1564`) identically on all 240 roots and extends it linearly to arbitrary E8 vectors (sums of roots). Note documented in the docstring: as in run 1941, `W^t` restarts at `t = 0..29` in parallel across the four `C4` frames rather than chaining 120 ticks sequentially.
   - Across all `240 * 30 = 7200` root-ticks, exact counts match run 1941:
     - `3596` body (time-like), `1280` light (null, every one a single active link `(0, 0, 0, +-1)` up to permutation), `1020` space (space-like), `1304` nothing (zero); `0/240` roots are pure light.
     - Matches `spacetime.link_reading` on every nonzero step.

2. **Agreement check & default decision**:
   - Tick-level plurality **disagrees** with day-level `"body"` (`frames=4`) on:
     - `16/182` day-level `"body"` roots, which tie at `(12 body, 12 light, 3 space, 3 nothing)`;
     - `12/30` moving deuterons (which belong to those tied `12=12` roots) and `12/30` at-rest deuterons (`6 body, 0 light, 0 space, 24 nothing`);
     - the forward-18 hydrogen sum `(0, -36, -48, -36)`, which has `11 body, 19 space` ticks (`space > body`);
     - `72/300` 4-distinct-slot helium-4 pairs (`48` with `13 body, 14 space, 3 nothing`; `24` tied at `12=12`).
   - Conversely, day-level `"space"` roots (`6/6` gluons, `18/18` one-root hydrogen `day=space`, `6/6` `ring` day-space, `24/30` quark day-space) have `body` as their tick-level plurality.
   - Therefore, following the brief's condition (*make it the default if it agrees with the day-level reading wherever that one says body*), **`frames=4` stays the default** of `arrives_as(v, frames=4)`, with `frames=1` (one frame `pi5`) and `frames="ticks"` (30-tick window) both supported.

3. **Caller audit**:
   - Checked all callers of `arrives_as` in `src/python/physics/`: `labels.py` (`GrainLabel.arrives_as`), `test_labels.py`, `test_seesaws.py`, `test_nucleon_force.py`. None broke (`test_nucleon_force` passes `frames=1`, `test_labels` and `test_seesaws` use the default `frames=4`).

4. **Census summary (full breakdown in `out.txt` and `lab_notes.md`)**:
   - **240 roots by `particles.particle(r).name`**: `W` (2/2 tick-body `(23,0,7,0)`), `gluon` (6/6 tick-body, day-space), `ring` (20/20 tick-body), `L`/`Lbar` (17 body, 2 mixed, 1 space each), `e`/`e^c` (3 body, 2 mixed each), `Q`/`Qbar` (27 body, 3 space each), `u`/`u^c` (13 body, 2 mixed each), `d`/`d^c` (28 body, 2 space each), `X` (8 body, 4 mixed).
   - **Hydrogen**:
     - `|k & l| == 1` (60): all 36 `day=body` are tick-body (`(18,0,6,6)` x12, `(15,10,3,2)` x24); the 6 `day=nothing` have `(12,0,0,18)` (tick-body); the 18 `day=space` have `(16,8,3,3)` x12 and `(20,0,6,4)` x6 (tick-body). Forward-18 sum: `(11 body, 0 light, 19 space, 0 nothing)`.
     - `|k & l| == 0` (30): `day=body` (18) splits into 4 body, 10 mixed (`14=14` x8, `15=15` x2), 4 space (`(11,0,18,1)`); `day=space` (12) are all tick-body.
     - `k == l` (10): `(0,0,0,30)` (`nothing`).
   - **Deuteron (30)**: 12 at-rest `(6,0,0,24)`, 12 mixed `(12,12,3,3)`, 6 body `(16,0,6,8)`; all-30 sum `(17 body, 0 light, 13 space, 0 nothing)`.
   - **Helium-4 (300 4-slot deuteron pairs)**: 228 tick-body, 48 tick-space (`(13,0,14,3)`), 24 mixed (`(12,12,3,3)`).
   - **Bare proton (10)**: all `day=body` (8 tick-body, 2 tied `(12,12,3,3)`).
   - **Bare neutron (10)**: 9 `day=body` (all 9 tick-body), 1 `day=space` (`(0,0,26,4)`).

---

## Part 2: Naming `two_views()["unseen"]` and tick-level two views

1. **Exact identification (`screen.unseen_direction()`)**:
   - `two_views()["unseen"]` is `<., s>` for **`s = (0, 1, 1, 1, 1, 0, 0, 0)`** (`<s, s> = 2`), which is the **unique pair `+-s` among the 20 neutral `ring` roots fixed by `C4`**.
   - Because `s` is a `ring` root (`places = (1, 2)`, `ring = (0, -1, 1, 0, 0)`), `pi5(s) = 0` and `<s, b> = 0`; because `C4 s = s`, `<s, C4^-i b> = <C4^i s, b> = 0` for all `i = 0..3`. Both views annihilate `s`.
   - Comparison against candidates (exact `sympy` rational ranks on all 240 roots):
     - **Reading A (`particles.CSB5`, `CRY-975`, `CRY-978`)**: exact rank-1 match to **`ring[2] - ring[1]`** (difference between ring places 1 and 2).
     - **`B - L` (`particles.b_minus_l`, `CRY-NEW-50`)**: distinct from every single `b_minus_l(., k0)` (`rank 2` for each `k0 = 0..4`), and an exact rank-1 match to **`(B - L)(1) - (B - L)(2)`**.
     - **Reading B (`CRY-981`, `CRY-1548`)**: orthogonal to the `A3` of copies `span(a_7, a_8, -theta)` (`rank 3 -> 4`) and independent of Reading B's copy label (`rank 2` on the 128 matter roots; takes `{-1: 4, 0: 8, 1: 4}` identically on every copy `1..4, -1..-4`).
     - **`C4` (`machine.tick.generations`)**: fixed by `C4` (`C4 s = s`), constant along every `C4` orbit (`(0,0,0,0)` x126, `(+-1,+-1,+-1,+-1)` x56 each, `(+-2,+-2,+-2,+-2)` x1 each).
     - **20 neutral `ring` roots**: matches `+-s` uniquely (`{-2: 1, -1: 6, 0: 6, 1: 6, 2: 1}` on the 20 ring roots).

2. **Tick-level two views (`screen.two_views_at_tick(t)`)**:
   - Single ticks `t = 0..29`: `rank(P1) = 4`, `rank(P4_t)` is `1, 2, 3,` or `4`, and `rank([P1, P4_t])` ranges over `5..8` (`8` at 8 ticks: `t = 1, 6, 7, 12, 16, 21, 22, 27`, with `0` unseen directions).
   - `shares_Y = False` at **every single tick `t = 0..29`**: hypercharge is the 30-tick sum `b`, not a single-tick projection.
   - Stacked across ticks `[P4_0, ..., P4_t]`: cumulative rank is `[3, 4, 5, 6, 7, 8, ...]` — it spans **all 8 dimensions of E8 by tick `t = 5`** (the first 6 ticks), leaving `0` unseen directions.

---

## Part 3 (Exploration): A `C4` at every point on a periodic `L = 8` BCC net

One un-tuned round in `sims/run2406/probe_net.py` (`128` BCC sites, tetrahedral links `S2_TAU`, `12` dictionary space steps):
- **Probe A1 (retarded four-link window from a local `W` source)**: all 4 neighbour sites receive a single link each, reading strictly `'light'` or `'nothing'` across all 30 ticks (`30/90` at-rest deuteron, `28/92` moving deuteron, `62/58` forward hydrogen, `48/72` proton/electron, `58/62` neutrino, `66/54` `d^c`).
- **Probe A2 (link-routed `C4` frames with `S4 = J/2 - I4` walk scattering)**: at step 1 (4 sites), all occupied sites are 1-link `'light'` (`4/4` deuterons/proton; `3 light + 1 nothing` hydrogen); at step 2 (10 sites), 2-link overlaps read `'body'` (`4 light, 6 body` for deuterons/proton; `6 light, 3 body, 1 nothing` hydrogen); by step 4 (29 sites), `S4` sign flips make most sites `'space'` (`24/29` at-rest deuteron, `23/29` moving deuteron/proton, `17/29` hydrogen).
- **Probe B (`CRY-NEW-192`/`193` dictionary carrier field step `Phi(x,t+1) = W Phi(x,t) + sum_c ad(E_c) Phi(x - e_c, t)`)**: over steps 1..3, deuterons (`1->4->6`, `4->4->13` sites), proton (`4->7->15`), neutrino (`4->7->16`), and electron (`4->7->15`) stay `100%` `day_form='body'` while 1-frame `pi5` splits frontier sites into `'light'` and `'body'`; `hydrogen_fwd` gives `5/5` body at step 1, `6` body + `1` space at step 2, `21/21` body at step 3; `quark_dc` starts `6/6` `'space'` at step 1 and mixes (`15` body, `10` space) by step 3.

---

## Verification

- `python3 scripts/registry.py check --branch`: `3586 records checked; 0 problems`.
- `python3 scripts/registry.py map`: `docs/MAP.md` (`2264` records), `docs/MAP-old.md` (`1322`), `docs/ESTABLISHED.md` (`124` named laws, `152` established results) rebuilt cleanly.
- `python3 scripts/spine_index.py --check`: `0 problems` (`2264` records, `0` unfiled).
- `python3 tools/check_imports.py`: `Import-rule check: 1114 files, 0 violating files, 0 violating edges`.
- `python3 tools/check_forbidden.py`: verified clean on all new/modified files.
- `cd src/python && PYTHONPATH=. ../../.venv/bin/python -u -m physics.tests.run_all`: `passed 417, failed 0, skipped 15, unticked 0 (388.0 s)`.
