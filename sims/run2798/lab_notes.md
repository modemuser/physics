# Run 2798: the tick against the clock

18 Dec. Branch `physics/tick-against-the-clock`. Module `physics.observer.atoms.ion_clock`, tests
`physics/tests/observer/test_phase_reach_observer.py`.

## Searched first

`scripts/registry.py find` with: clock phase reach; tick length Planck time. Grep of the package, the tests and the
papers for brewer, clock, event of two, ticks per event, omega/alpha, year, halvings.

What exists:
- CRY-NEW-508 (run 2714; `physics.modem.reach`, `tests/modem/test_phase_reach_modem.py`): the icosian counts of norm
  2^l cover PU(2) at the optimal rate, l(eps) = 3 log_4(1/eps) events of two, 83 at 1e-18 of a turn.
- `physics.observer.si.tick_seconds()` and `tests/observer/test_si.py::test_the_tick_is_our_planck_time_and_needs_no_setting`:
  the tick is the Planck time, no Setting.
- `physics.data.clocks` (registry/data/clocks.csv): Brewer et al. 2019, systematic 9.4e-19, stability 1.2e-15 at 1 s,
  the line's wavelength 267 nm as printed. No frequency; nu = c/lambda from the wavelength.
- `tests/observer/test_phase_reach_observer.py::test_target_brewer_2019_one_ion_in_one_second_reaches_the_aluminium_clock`:
  passes already. It takes as many letters as ticks in ONE SECOND (one event of two a tick, not said as an assumption)
  and compares the phase reached, over the turns of the line in that second, with 9.4e-19.
- The book (two-turns-braid, negative-results) already says the clock target is reached with the tick the Planck
  time. The article (three places) and the letter still say it waits on a length of the tick: they are behind.
- How many ticks an event of two takes: no function, no Setting, no test. The package's statements near it:
  `modem.projection.body()` = `tick_laws.year()` = 4 days = 120 ticks, "what a body lives"; the ansatz
  `gravity_halvings` = 120, "halved once per tick of the body", with CRY-NEW-579 (run 2796)
  weak_per_day 2^-gravity_halvings = 2^-year; test_numbers: "one half: the half of an event of two".

New relative to these: the comparison inside ONE PERIOD of the clock (not one second): (a) one tick as a part of the
period against the clock's fractional uncertainty, (b) the events of two the clock's precision costs against the
ticks one period holds, as a bound on the ticks per event of two, and two candidate durations of an event under that
bound. No earlier record or test has a bound on the ticks per event.

## Tested

(a) t_P nu < 9.4e-19, nu = c/lambda the clock line's frequency.
(b) l(9.4e-19 of a turn) events of two, each of k ticks, fit in one period: l k t_P <= 1/nu, i.e. k <= N,
    N = 1/(nu t_P l).
(c) two candidates for k, computed both, neither adopted, no setting: (i) k = the year (an event is of bodies, a
    body lives a year); (ii) k = 1 (one halving a tick: the year's ticks over gravity's halvings).

## Predicted BEFORE running

- nu = c/267 nm ~ 1.123e15 Hz; t_P = 5.39e-44 s; one tick is t_P nu ~ 6e-29 of a turn, against 9.4e-19: (a) holds
  by ten orders of magnitude.
- One period holds 1/(nu t_P) ~ 1.65e28 ticks. The clock's precision costs about 83 events of two (CRY-NEW-508 gives
  83 at 1e-18; 9.4e-19 is within a letter of it). So N ~ 1.65e28/83 ~ 2e26 ticks per event of two.
- (i) k = 120: 83 x 120 ~ 1e4 ticks ~ 5.4e-40 s, a part 6e-25 of the period, margin ~ 1.7e24.
- (ii) k = 1: 83 ticks ~ 4.5e-42 s, a part 5e-27 of the period, margin ~ 2e26.
- Both candidates lie under N; the comparison cannot tell them apart.

## Results (computed, floats; `out.txt`)

Seen red first: both new tests failed on the missing module `physics.observer.atoms.ion_clock`; green after it.

- nu = c/lambda = 1.1228e15 Hz (lambda = 267 nm as Brewer et al. print it); t_P = 5.3912e-44 s.
- (a) one tick is t_P nu = 6.053e-29 of a period, against 9.4e-19: smaller by 1.6e10. Predicted ~6e-29: met.
- One period holds 1/(nu t_P) = 1.652e28 ticks. Predicted ~1.65e28: met.
- (b) l(9.4e-19 of a turn) = 83 events of two (median target, measured constant c = 0.314; 3 log_4(1/eps) is 85.8
  with eps in radians). Bound: the events fit in one period as long as an event of two takes
      k <= N = 1/(nu t_P l) = 1.990e26 ticks.
  Predicted ~2e26: met.
- Candidates, both computed, neither adopted, no setting:
  (i) k = year = 120 ticks: 9960 ticks, 5.370e-40 s, 6.03e-25 of the period, margin N/k = 1.659e24.
  (ii) k = 1: 83 ticks, 4.475e-42 s, 5.02e-27 of the period, margin 1.990e26.
- No prediction failed.

## Whether the ticks per event of two are fixed

They are not. No function, Setting or test of the package says how many ticks an event of two takes.
What the package says near each candidate:
- (i) the year: `modem.projection.body()` ("the year = 4 days = 120, what a body lives", tick_laws.year). That an
  event of two is of bodies and so takes a body's life is the owner's guess; no code says it.
- (ii) one a tick: the ansatz `gravity_halvings` ("halved once per tick of the body (120)") with CRY-NEW-579
  (weak_per_day 2^-gravity_halvings = 2^-year: 120 halvings in a year's 120 ticks); test_numbers reads one half as
  "the half of an event of two"; and the earlier test of this module,
  `test_target_brewer_2019_one_ion_in_one_second_reaches_the_aluminium_clock`, counts "as many letters as ticks in a
  second", which is one event of two a tick, taken without saying so.
The existing tests therefore lean on (ii) by use, not by proof. The clock cannot tell the two apart: both lie 24 to 26
orders under N.

## Slips and limits

- The frequency is c/lambda from the printed wavelength (three digits), not the clock's measured frequency, which is
  not in physics.data; none was added (ten orders of margin; a 0.2 per cent change in nu changes nothing said here).
- 83 is read from the covering rate for the median target; no word of 83 letters was built (as in CRY-NEW-508).
- The clock's number is its systematic uncertainty, read as a part of a turn within one period. Its stability
  (1.2e-15 at one second) is not compared here.
- The book already said the target is reached; the article and the letter were behind and are brought in step.
- Marks: only CRY-NEW-508 is marked; a comment for the coordinator stands at each place where the new record (and
  CRY-NEW-585, on another branch) should be marked.

## Record, drafted (not written to the registry)

Title: The tick against the best clock: one tick is 6.05e-29 of a period of the aluminium ion clock (Brewer et al.
2019, 9.4e-19), and the 83 events of two its precision costs fit in one period as long as an event of two takes
fewer than 1.99e26 ticks; the ticks per event of two are not fixed by the package.

Statement: Computed in floats (run 2798; physics.observer.atoms.ion_clock; tests/observer/test_phase_reach_observer.py,
two new targets, green). With the tick the Planck time and no setting (si.tick_seconds, t_P = 5.391e-44 s) and the
clock line nu = c/lambda = 1.1228e15 Hz (lambda = 267 nm as printed): (a) t_P nu = 6.053e-29 < 9.4e-19; one period
holds 1/(nu t_P) = 1.652e28 ticks. (b) A phase to eps = 9.4e-19 of a turn costs l = 83 events of two for the median
target (l = 3 log_4(1/eps) to leading order, CRY-NEW-508), and l k t_P <= 1/nu holds for k <= N = 1/(nu t_P l) =
1.990e26 ticks an event of two. Two candidates, neither adopted: k = year = 120 (what a body lives), 9960 ticks =
5.37e-40 s, margin 1.66e24; k = 1 (a halving a tick, CRY-NEW-579), 83 ticks = 4.47e-42 s, margin 1.99e26. New relative
to CRY-NEW-508 and the one-second test: the comparison inside one period and the bound N.

Status: computed. Kind: result (a target hit: Brewer et al. 2019, Phys. Rev. Lett. 123, 033201; match: bound met by
24 to 26 orders; adds: the bound on the ticks per event of two).

Open (open_class: assumption): how many ticks an event of two takes is not fixed by the package; the one-second test
takes one a tick without saying so. The frequency is from the printed wavelength. Rung/section: two-turns-braid.

## Slips of the run

- The first wording in the article's section 2 put six more inline formulas into one paragraph and failed
  `test_the_article_keeps_its_cadence_2`; the sentence was cut to two formulas, the candidates' numbers stay in the book.
- The new module changed the import order: `sims/run2795/dsm.json` and `dsm.md` regenerated with `tools/dsm.py`
  (`test_dsm_data_matches_live` failed before that).
- A comment for the coordinator first swallowed the rest of a book paragraph (no line break after it); fixed before any test ran.
