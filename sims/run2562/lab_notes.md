# Run 2562: bare numbers in the package, a ratchet (firm rule 10)

Firm rule 10 (14 Dec): a number appears only as the output of a tested law, at the storey that first builds it or
where it meets a measurement, never on its own; formulas, not lists of values. This run makes the rule a test:
`tests/test_numbers.py` scans the package for bare numbers, in the style of
`tests/test_config.py::test_put_ins_and_constants_live_in_config` (which scans for typed CODATA values), and holds the
count per module in `tests/numbers_baseline.json` as a ratchet.

## Searched first
- `registry.py find numbers numerology`: 507 records hold half the words; the nearest are CRY-604 (the open number T/W
  for G, with a table of T values, "standing numerology with no mechanism" on the age lead), CRY-402 (an anti-numerology
  audit of sin^2 theta_W in an old trial), BOT-248 (no layer law fits the slabs). None is a scan of the code.
- `registry.py find bare literal`: 182 records, all about runs (CRY-1782 and its kin); none about the package's literals.
- `seen.py numerology`: map lines only (BOT-125, BOT-248, WAL-153, COS-047, CRY-604, CRY-402 to CRY-412). `seen.py "bare
  numbers"`: nothing.
- In the package: `tests/test_config.py::test_put_ins_and_constants_live_in_config` catches typed CODATA values (seven or
  more significant digits within 1e-8 of a CODATA row); nothing catches a typed 2/9, a typed 240 or a table of fractions.
- New here: the first test that counts every bare number in the package, module by module.

## Predictions (before the code)
1. Total bare numbers in the package: between 1500 and 3000 (146 modules, about 35 000 lines).
2. The leaders: the nuclear modules (`nuclei/chart.py`, `nuclei/few_body.py`, `nuclei/force/*`), the sheets
   (`views_sheet.py`, `machine_sheet.py`, `cheatsheet.py`), `labels.py`, `particles/masses.py`, the atom's field
   (`atoms/field/*`), and the modem's `numbers.py`.
3. About a third of the modules have no hit.
4. The scan runs in well under a second.

## The rule as coded (`tests/test_numbers.py`, an `ast` walk; the module docstring is the full statement)
A number is a numeric literal with its sign, `a / b` of two literals, `Fraction(a, b)` of literals, or `sqrt(a)` of a
literal; a table of numbers counts once an entry. It is allowed when its value v is
$$ v \in \{\, n : |n| \le 12 \,\} \;\cup\; \{\pm\tfrac12\} \;\cup\; \{10^k : k \in \mathbb Z\}, $$
or the root of such a value: the storeys E0 to E12 and the counts below the last one, the half of an event of two, and
the decimal prefixes and tolerances, which carry no physics. Everything else is bare: 1/3, 2/9, 16, 30, 240, 0.25.
Not scanned: `config.py` (the ledger), `codata.py` and the four `measured.py` (where a number meets a measurement), and
numerics settings by name: a value assigned, passed as a keyword, given as a default or looped over by a `for`, when a
part of the name (split at `_`) is a numerics word (tolerances; step and iteration counts; the size of the computing net
or basis, `L`, `l_box`, `n_quad`; Monte Carlo seeds, walkers, burn-in; print precision; drawing sizes and colours). The
one way out for a single number is `# number: <reason>` on its line, with a reason after the colon.
The ratchet: `tests/numbers_baseline.json` holds the count per module; a count that grows, or a new module with a hit,
fails and lists the module's hits; a count that falls fails until the baseline is lowered with
`python -m physics.tests.test_numbers --lower`, which refuses to raise any count.

## Results
- Red first: with no baseline every module with a hit failed (90 modules listed).
- Then the first baseline: 820 bare numbers in 90 of the 140 scanned modules (146 in the package, 6 not scanned).
  By kind: 463 whole numbers above twelve, 274 decimals, 77 ratios of literals, 6 roots.
  The most common: 16 (47 times), 240 (34), 30 (23), 0.25 (22), 15 (18), 0.2 (18), 0.3 (17), 14 (16), 1.5 (16),
  Fraction(-1, 3) (15), 24 (14), 60 (13). The 240 is E8's root count typed where `len` of the roots would say it; the
  30 is the day typed where `DAY` would say it; Fraction(-1, 3) is a charge typed in a table.
- The fifteen modules with the most:

| bare numbers | module |
|---:|---|
| 113 | quantum/spin.py |
| 66 | atoms/walkers/signed.py |
| 60 | atoms/walkers/feynman_kac.py |
| 50 | machine/plate.py |
| 30 | cheatsheet.py |
| 25 | atoms/hydrogen.py |
| 25 | atoms/valence.py |
| 21 | nuclei/chart.py |
| 20 | modem/screen.py |
| 18 | nuclei/chart_shake.py |
| 16 | atoms/field/screened.py |
| 16 | thermo/boltzmann.py |
| 15 | nuclei/nucleus_views.py |
| 13 | e8/series.py |
| 13 | light/kernel.py |

- Tests: `test_rule_on_examples` (the rule on seventeen hand-made lines), `test_ratchet_both_ways` (grow, new module,
  fall), `test_no_new_bare_numbers` (the package against the baseline), `test_top_modules` (the table above; the scan
  takes 0.7 to 0.8 s, the whole module 1.6 s). All four pass. The ratchet was also checked end to end: a baseline one
  below the count failed with the module's hits listed, one above it failed asking for `--lower`, and the restored
  baseline passed.

## Predictions against results
1. Total 1500 to 3000: failed. 820 (945 with the first, narrower list of numerics words).
2. The leaders: mostly failed. The nuclear modules, the sheets and the atom's field are in the table but not at its
   top; `labels.py` has 3, `particles/masses.py` 2, `modem/numbers.py` 11. The top is the spin module (its 16 x 16
   matrices typed as 16, j = 3/2 typed as 1.5, and a figure's coordinates), the two Monte Carlo walkers (box sides,
   step sizes and step counts passed by position, not by name) and the plate (240 typed 24 times, RGB colours).
3. About a third of the modules with no hit: held, 50 of 140 (36%).
4. Under a second: held.

## Slips
- The first numerics list missed the names this package uses for its nets and walkers (`L`, `n_walkers`, `n_burn`,
  `dtau`, `seed` loops); the scan then gave 945. Widened to the words in the docstring, 820.
- Adding `l` (for the side `L` of the computing box) to the numerics words made the example `L = 137  # number:` pass
  for the wrong reason: the name, not the empty marker. The example now uses another name.

## Limits
- The scan sees typed numbers, not meaning: `2 ** 8` or `13 - 1` pass as arithmetic of small counts. It catches the
  plain typed number and the table of them, which is the case rule 10 names.
- A name with a numerics part exempts whatever is assigned to it, physics or not: `L = 137` passes.
- Numbers inside strings (the cheat sheet's LaTeX, f-strings) are not scanned.
- Powers of ten pass, so a typed scale such as 1e40 passes.
- The ratchet counts per module: a bare number taken out and another put in the same module keeps the count and passes.
- Drawing code is scanned like physics: a figure's coordinates and colours count when passed by position.
- Not yet in `tests/run_all.py` (not edited here).
