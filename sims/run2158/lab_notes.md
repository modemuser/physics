# run 2158: the nuclear binding formula with a referee's eye (9 Dec 2026)

Subject: sections 5 (shell gaps), 6 and 7 of `notes/NUCLEUS.md`: the formula of `src/python/physics/nucleus.py` against the
measured table `registry/data/iaea_ground_states.csv`. A subagent's run. Nothing outside this folder was changed
(the formula's module is changed in memory only for the scans). Run: `PYTHONPATH=. .venv/bin/python sims/run2158/run.py`
(7 s). Files: `predictions.md` (closed before computing), `run.py`, `out.txt`, `results.json`, `draft_record.json`.

All numbers here are floats and comparisons with measurement: a guide, never a result of the tower. The exact counts
on five and eight places are runs 2156 and 2157 and are not repeated.

## Searched first

`registry.py find` and `seen.py` with 'binding energy', 'nucleus', 'helium', 'semi-empirical', 'magic', 'nickel',
'drip line', 'mass formula'. On file: STA-047 (Newton's binding energy of two bodies: another subject); MAT-088
(parked outline 'the atomic nucleus', nothing checked); CRY-158, CRY-491 to CRY-493 (old target archive: a Yukawa
deuteron on a net with twelve neighbours, Bohr and Wheeler, a Weizsacker form in Lean marked 'shape, not a result');
CRY-1570 (helium from the cold start: another subject); CRY-1834 (run 2153, the eight places). No record of a nuclear
binding formula, no diamond for binding energies, closures, nickel-56 or the drip line. `seen.py` finds only
`notes/DECK-PLAN.md`'s own sections of 8 and 9 Dec. So everything below is new relative to the registry; relative to
`notes/NUCLEUS.md` the new things are marked NEW.

## The table (question 1)

IAEA Live Chart of Nuclides, ground states (`nds.iaea.org/relnsd/v1/data?fields=ground_states&nuclides=all`; named in
`holodeck/build_table.py` and `notes/DECK-PLAN.md` line 1199; fetched 8 Dec 2026, file date 8 Dec 11:59; committed in
56e5d919). 3386 rows; the file's own column `Extraction_date` says 2023-10-18 on every row (the IAEA's stamp, not the
day of the fetch). Which mass evaluation stands behind it the file does not say (AME2020, from memory). Binding is in
keV a nucleon with its error `unc_ba`; `me_systematics = Y` marks the evaluators' estimates (808 rows), left out.

- 2540 measured bindings with Z, N >= 2; 2457 of them with A >= 16 and Z, N >= 8 (the fit set). Held.
- Errors of a nucleus's binding (unc_ba x A): median 0.006 MeV, mean 0.025, largest 0.84; 132 over 0.1 MeV, 13 over
  0.5. So the measured errors are 100 times below the formula's miss and play no part in any comparison here.
- NEW: the loader in `test_nucleus.py` rounds to 1 keV a nucleon before multiplying by A: mean 0.03 MeV, up to
  0.125 MeV a nucleus, five times the median measured error. Harmless at 1.7 MeV; not needed.
- NEW: the measured masses end at N = 160, Z = 110 (A = 270); 333 nuclei have N > 126. The write-up's 'they reach
  about 177' is true of the alpha energies in the file (column `qa`), not of the masses.

## Reproduction (question 1): held

`src/python/physics/tests/test_nucleus.py`: 23 of 23 pass. Recomputed from `nucleus.py` and the CSV:

| | write-up | here |
|---|---|---|
| mean miss, 2540 nuclei | 1.69 | 1.687 (rms 2.213, signed -0.059) |
| PAIR, UNIT read again on the 2457 | 5.280, 1.031 | 5.2799, 1.0309 |
| wave by size 16-59, 60-99, 100-149, 150-208, 209 up | -0.10, +1.09, -1.30, -0.70, +1.90 | -0.10, +1.09, -1.30, -0.70, +1.90 |
| neutron gaps: number, correlation, mean miss | 2047, 0.78, 0.58 | 2047, 0.780, 0.582 (triples centred on A >= 16) |
| past 126 neutrons, end 184 / 258 / none | 2.45 / 2.89 / 4.49 | 2.451 / 2.890 / 4.488 |
| whole table, the same three | 1.686 / 1.711 / 2.073 | 1.686 / 1.711 / 2.073 |

Gap by closure, measured / ours (A >= 16 triples): 8: 10.2 / 10.6; 14: 5.2 / 7.7; 20: 4.4 / 7.0; 28: 5.2 / 6.1;
50: 4.7 / 2.6; 82: 4.5 / 2.4; 126: 3.6 / 3.3; elsewhere 1.2 / 1.2. Not reproduced as printed: 'elsewhere 0.9 / 1.1'
and '8: 8.6 / 9.7' (the latter is 8.5 / 9.7 with every triple, n = 2081, where the correlation is 0.82 and the miss
0.62); the write-up mixed two selections. Small.

NEW, and it weakens the gap figure: **the textbook formula with no closure in it at all scores 0.73 and 0.65 MeV on
the same 2047 gaps** (ours 0.78, 0.58). Most of the correlation is the smooth fall of the curvature with size. With
the five terms' own gap taken off both sides the correlation of measured with ours is 0.54; at the seven closures
alone (89 gaps) 0.54 with a mean miss of 2.1 MeV; away from them ours 0.76 / 0.51 against the five terms' 0.77 / 0.56.
So '0.78' says little; the honest statement is the table by closure: right at 8, 28 and 126, too strong at 14 and 20
(by 2.5 MeV, since `inner`), too weak at 50 and 82 (by 2 MeV).

## The ledger (question 2)

    B(Z, N) = u B(He-4) + PAIR (P(u) - 1) - UNIT [ push + 1/4 (layers + inner) + odd ] - BIT x kind,   u = A/4
    push = Z^2 S(A/2) - Z,   kind = log2 C(A, A/2) - log2 C(A, Z),   BIT = 20 ln 2 B(d)
    layers = s_Z x_Z + s_N x_N - (s_Z + s_N)/2 x_Z x_N,  x = 4 f (s - f)/s^2;   odd = 3 rim (Z mod 2 + N mod 2)

each cost less helium-4's own for each unit, and B = the most over all smaller nuclei reached by taking nucleons off.

| What goes in | Value | Class | What the table would take if it were free (this run) |
|---|---|---|---|
| B(He-4) | 28.296 MeV | measured input; makes helium-4 exact by construction | |
| B(d) | 2.224 MeV | measured input; used only inside BIT | |
| PAIR | 5.280 MeV | FITTED | read from halves: 5.27 to 5.30 |
| UNIT | 1.031 MeV | FITTED; it is the weight of Z^2 S, the textbook's Coulomb number | 1.029 to 1.042 |
| push 1 | | not a put-in: it is the normalisation of UNIT (the test file already calls it loose) | |
| S(k), k = A/2 pixels | | COUNTED (the raster's Green function); that a nucleus spans A/2 pixels and the least S over four centres are READINGS | |
| P(u) to ten units | | COUNTED | |
| P(u) from eleven units | three numbers | fitted to the counted piles of 10 to 80 units, not to the table; linear between whole u is a choice | |
| one pair left out | 1 | CHOSEN with the table in view (0 and 3 give 2.4) | 0.88 (1.705 against 1.713) |
| kind: log2 C(A, A/2) - log2 C(A, Z) | form | READING (bits to say which nucleons are protons); to second order the textbook's (N - Z)^2 / A; the bracket's own shape is the unshared (N - Z)^2 / 2 | |
| BIT = 20 ln 2 B(d) | 30.83 MeV | the 20 is a count in the notes (two rings of ten; run 2156's subject); 'shared over visits of twenty at the deuteron's worth' is a READING found after the fitted worth (30 counts x 1.033 = 30.99) was known | 31.12 one at a time, 31.24 with all free: 1 per cent |
| layers: the shape s x, the closing-together half | form | CHOSEN with the table in view (DECK-PLAN, 8 Dec, 'the layer weight', 'two kinds in one outermost layer') | |
| LAYER | 1/4 | CHOSEN with the table in view | 0.257 one at a time; 0.300 with all free |
| inner: on, weight 1/4, range 8 to 28 | | CHOSEN with the table in view on 9 Dec to level the wave; the reason is a reading | weight 0.227 to 0.243; upper end 20: 1.77, **28: 1.686**, 50: 2.23; the lower end does not matter (0, 2 or 8: the same) |
| odd: 3 rim, weight 1 | | READING ('three light links, open by the rim'); weight chosen | 0.86 one at a time, 0.96 with all free |
| closures 2, 6, 8, 14, 20, 28, 50, 82, 126, 184 | ten integers | READ OFF THE MEASURED TABLE. On file as counts (notes only): 8, 20 and 28 from fours on five places | taken out one at a time: 6: 1.683, 8: 1.684 (not needed), 14: 1.78, 20: 1.88, 28: 1.94, 50: 3.32, 82: 4.05, 126: 2.91; no closures at all: 6.35 |
| no nucleon held at a loss | a rule | no number; READING | without it 1.850 (it works below 16 nucleons and on the neutron-rich edge) |

NEW: with all seven weights free at once (pair, constant, push, layers, inner, odd, bit; least squares on the 2457,
before the rule) the mean miss goes from 1.713 to 1.661: **0.05 MeV**. Every put-in weight sits within 0.6 to 16 per
cent of what the table would take. The formula is at the optimum of a family of seven weights; the simple ratios
(1, 1/4, 1/4, 1, 1) are where a fit puts them.

**Effective number of adjusted things.** Fitted outright: 2. Set with the table in view and sitting at the fitted
optimum: 6 (pairs left out; the bit's 20; LAYER; inner's weight; inner's upper end; odd's weight), plus one form
choice with a half in it (closing together). Integers read off the table that the fit needs: 6 (14, 20, 28, 50, 82,
126) and the end of the last layer (184 or so). So about 9 adjusted numbers and 7 integers, **about 15 in all, not 2**.
What is not adjusted: the two measured inputs, S(k), P(u), the rule.

Out of sample (NEW): PAIR and UNIT read from the even-even nuclei alone (642) score 1.69 on the rest; from a random
half, 1.67; from A >= 100, 2.04 on the lighter; from A < 100, 3.99 on the heavier (PAIR 5.30, UNIT 1.042: one per
cent of UNIT is 4 MeV at the heavy end). The two fitted numbers are stable; they do not extrapolate upward from the
light half.

## The yardstick (question 3)

Textbook form, fitted here by least squares on the same 2540:

    B = a_V A - a_S A^(2/3) - a_C Z (Z - 1) / A^(1/3) - a_A (N - Z)^2 / A + a_P delta / sqrt(A),   delta = +1, 0, -1

    a_V = 15.290, a_S = 16.470, a_C = 0.6870, a_A = 22.196, a_P = 12.590 MeV
    (on the 2457: 15.566, 17.341, 0.7052, 22.880, 12.424; with Z^2: 15.267, 16.087, 0.6853, 22.339, 12.655)

Shell correction (b), two forms, both written here with no number from memory except the list of closures:
(b1) a_1 F + a_2 F^2 with F = nucleons of both kinds to the nearest of 2, 8, 20, 28, 50, 82, 126, 184 (a form in use
in the literature, from memory; coefficients fitted here: -0.532, 0.0074); (b2) the textbook's five plus ONE weight
on our own open-layer count (layers + inner, our closures): the weight comes out 0.340 against our UNIT/4 = 0.258.

| Formula | fitted numbers | also put in | mean miss | rms | mean miss A >= 16 |
|---|---|---|---|---|---|
| **ours** | 2 | about 7 set with the table in view, 7 closures, 2 measured inputs | **1.687** | 2.213 | 1.689 |
| five terms | 5 | nothing | 2.506 | 3.537 | 2.441 |
| five terms, fitted on the 2457 | 5 | | 2.465 | 3.643 | 2.369 |
| five + valence shell (b1) | 7 | 8 closures | 2.011 | 2.970 | 1.933 |
| five + our layers and inner (b2) | 6 | our closures, layer shape, inner | 1.914 | 2.687 | 1.835 |
| five + our layers without inner | 6 | | 2.025 | 2.936 | 1.942 |
| ours without the rule of no loss | 2 | | 1.850 | | 1.785 |

**Plainly: 1.69 MeV is better than the textbook's five terms (2.51) by 0.8 MeV, and better than the two simple shell
corrections written here (1.91 and 2.01) by 0.2 to 0.3 MeV, at about the same total ledger (15 against 14 or 15).**
It is not 'two numbers against five'. Not computed here: the published mass formulas with full shell corrections,
which reach well under 1 MeV with ten to thirty numbers (from memory: sources not checked); against those ours is
several times worse.

Where each wins (mean miss; ours | five | five + valence | five + our layers):

| Region | n | ours | five | b1 | b2 |
|---|---|---|---|---|---|
| A 4-15 | 56 | **1.64** | 5.41 | 5.49 | 5.43 |
| A 16-39 | 183 | **2.43** | 3.99 | 3.93 | 3.77 |
| A 40-99 | 593 | **1.86** | 2.54 | 2.23 | 2.02 |
| A 100-149 | 628 | 1.82 | 2.36 | **1.25** | 1.37 |
| A 150-208 | 704 | **0.94** | 1.45 | 1.53 | 1.42 |
| A 209 up | 376 | 2.23 | 3.51 | 2.39 | **2.16** |
| N or Z within 1 of 8, 20 | 165 | **2.24** | 3.99 | 4.68 | 4.29 |
| within 1 of 28 | 104 | **1.28** | 1.83 | 2.50 | 1.80 |
| within 1 of 50 | 160 | 2.38 | 3.52 | **1.67** | **1.67** |
| within 1 of 82 | 175 | 2.22 | 4.17 | **2.17** | 2.39 |
| N within 1 of 126 | 40 | **1.03** | 5.21 | 1.49 | 2.08 |
| far from every closure, A >= 40 | 1254 | **1.50** | 1.90 | 1.62 | 1.51 |
| N = Z, A >= 16 | 35 | **1.75** | 2.61 | 2.26 | 1.89 |

Ours wins the light nuclei by a wide margin (helium-4 is put in, the units are alphas, and the rule of no loss does
the neutron-rich edge), the closures at 8, 20, 28 and 126, and the band 150 to 208. The textbook with a shell term
wins 100 to 149 and the closure at 50 (ours is too weak there: tin-100 -6.8, tin-132 -6.4 MeV), and ties at 82 and
at the heavy end. By name (formula less measured; ours | five | b1 | b2): calcium-40 -1.1 | +2.6 | +5.7 | +7.4;
nickel-56 +0.15 | -2.9 | +0.9 | +3.0; lead-208 +0.25 | -10.1 | -3.1 | +2.4; uranium-238 +2.5 | +5.5 | +3.4 | +2.0;
beryllium-8 -2.9 | +0.3; carbon-12 -2.2 | -0.4; nickel-78 is not a measured binding in the file.

## What is ours and not the textbook's (question 4): fit-free tests

(a) **The size of the (N - Z)^2 / A term.** Ours to second order:

    BIT x kind ~ 20 ln 2 B(d) (N - Z)^2 / (2 ln 2 A) = 10 B(d) (N - Z)^2 / A = 22.24 MeV (N - Z)^2 / A.

The textbook fit on the same table reads a_A = 22.20 (all), 22.88 (the 2457), 22.34 and 23.02 with Z^2: ours is
within 0.2 to 3.5 per cent with no number fitted for it. STRUCTURE: none on the map; in the notes, the changer's
square (N - Z)^2 / 2 and the two rings of ten. READING: the sharing over A/20 visits and the deuteron's worth. Limit
of the test (NEW): add a surface part (N - Z)^2 / A^(4/3) to the textbook form and its fitted volume number becomes
27.5; so 'the table's a_A' is 22 to 27 depending on the form, and the match at 1 per cent is a match to the
five-term form. The expression was found after the fitted worth was known (30.99): a post hoc hit, a lead.

(a') The bracket's own shape, the unshared c (N - Z)^2 / 2: beside the textbook's five it takes c = +0.026 MeV and
lowers the miss from 2.51 to 2.09, the same gain as the surface part above; beside ours the write-up found 0.0026
(ten times less). The size depends on what stands beside it: no number to quote.

(b) **Nickel-56 as the limit of fourteen fours.** Fit-free, on the measured line N = Z of whole fours: what the last
four is worth beyond its own 28.296 MeV, B(u) - B(u - 1) - B(He-4), for u = 12 ... 18:

    measured  7.7  8.0  8.0 | 2.7  2.6  2.3  2.2        (the bar after u = 14, nickel-56)
    ours      5.4  6.8 10.3 | 1.8  2.6  3.1  3.4
    five      6.1  5.6  5.1 | 4.5  4.0  3.5  2.9
    five+b1   4.5  7.5  7.2 | 2.7  2.4  2.1  1.8

The measured worth of a further four falls from 8.0 to 2.7 MeV exactly behind the fourteenth and stays there; B/A on
the line N = Z has its top at Z = 28 (8.643 MeV). That is the measured content of 'nickel-56 is the limit'. The
formula shows it because 28 is in its list of closures (so does the textbook with 28 in its list); what would be
ours is the exact count of fourteen fours (run 2156's subject), not the formula. Also: the top of B/A on the whole
table is nickel-62 (28, 34: 8.795); ours puts it at the same nucleus (8.822), the five terms at iron-58 (26, 32).

(c) **8, 20, 28 from fours on five places** (counts 4, 10, 15 fours give 8, 20, 30; the raster gives 14, so 28).
Fit-free: mean measured gap 2B(n) - B(n - 2) - B(n + 2), both counts even, neutrons 4 to 40:

    4: 7.9  6: 9.6  8: 8.3  10: 3.9  12: 4.0  14: 5.4  16: 5.3  18: 3.3  20: 4.3  22: 2.0  24: 2.2  26: 2.4  28: 5.1  30: 2.6  32: 2.4

28 stands out of its neighbours by a factor two, 30 does not: the raster's 14 fours, not the plain count's 15, is
what is measured. 20 stands out less (4.3 against 3.3 and 2.0). 14 and 16 are as large as 28: the measured table
has gaps the count of fours does not give, and 6 is the largest of all (with 4 and 8: the light end is all
curvature). Protons the same picture (28: 6.8 against 4.0 and 3.6). Above 40 the gaps are at 50, 82, 126 and
nothing else comes near (next: 56 and 152 at 1.2 to 1.3).

(d) **The alpha as unit.** Measured B - u B(He-4) on N = Z, u = 2 to 14, as k times a count: k (P(u) - 1) leaves
rms 3.45 MeV (k = 2.38); k P(u) leaves 2.76 (k = 2.29); k (u - 1) 3.73; k u(u - 1)/2 9.5. So the excess goes as the
touching pairs at 2.3 to 2.4 MeV a pair, and leaving one out is not better than counting all on this bare test (in
the formula the push carries the rest and PAIR is 5.28). Beryllium-8: measured -0.09 MeV against two helium-4, which
is 'one pair left out' to the letter; but the formula gives -2.97 (it charges the push and gives nothing back). That
the binding of the light N = Z nuclei goes as a count of bonds between alphas is, from memory, a published result of
the 1930s (the alpha-particle model, with about 2.4 MeV a bond): a published relative; source not checked.

(e) **The series of closures is the textbook's** (NEW, by hand and in `out.txt`): with n = m - 1,

    2 [ C(m, 3) + m - 1 ] = (n^3 + 5 n) / 3 = n (n - 1)(n + 1)/3 + 2 n = 2, 6, 14, 28, 50, 82, 126, 184, 258,

a doubled tetrahedral number (0, 2, 8, 20, 40, 70, 112, 168) plus 2n. From memory this is exactly the shell model
with the spin-orbit term (Mayer; Haxel, Jensen, Suess, 1949): the oscillator's closed shells 2, 8, 20, 40, 70, 112,
168 (doubled tetrahedral numbers) plus the one level of 2n states brought down from the next shell (the level with
the largest spin, 2j + 1 = 2n). So the '+ m - 1 that nothing yet counts' has a textbook name, and 6 and 14 are that
series' first members (sub-closures in the textbook). Source not checked here: a target, to be cited when it is.
It also says what E8 would have to supply: a reason why exactly one row of the next layer closes with the layer.
From 28 on the series' 184 is the textbook's own next closure for neutrons (from memory).

## The layer after 126 and our prediction (question 5)

No closure at 184, because a ninth place is not a root of E8.

**The masses** (333 nuclei, N = 127 to 160, Z = 80 to 110; median error 0.008 MeV, largest 0.2). End of the neutron
layer after 126 at E, PAIR and UNIT read again each time; mean miss whole table / past 126 / signed past 126:

    E     172    176    180    184    188    192    196    200    210    220    258    none
    all   1.795  1.751  1.715  1.686  1.664  1.650  1.640  1.635  1.634  1.645  1.711  2.073
    >126  2.80   2.66   2.54   2.45   2.39   2.36   2.34   2.35   2.39   2.49   2.89   4.49
    sign  +2.65  +2.45  +2.26  +2.09  +1.93  +1.79  +1.66  +1.53  +1.27  +1.05  +0.49  -1.10

A broad minimum at 196 to 210; 184 is not singled out. Paired bootstrap over the 333, difference of mean miss with
its standard error (nuclei drawn singly; whole elements drawn, the harder test since neighbours are not independent):

    258 less 184:   +0.44 +- 0.10; +- 0.27  (1.6 standard errors by elements)
    none less 184:  +2.04 +- 0.19; +- 0.57  (3.6)
    none less 258:  +1.60 +- 0.11; +- 0.32  (5.0)
    200 less 184:   -0.10 +- 0.04; +- 0.08
    172 less 184:   +0.35 +- 0.04; +- 0.07

With the layer's cost past 126 as a free parabola a f - b f^2 (f = N - 126) the masses take a = 1.62 MeV a neutron,
b = 0.038, back to zero at N = 169 (+- 1 by bootstrap, which is far too narrow: it is the form that decides), and the
miss past 126 falls to 1.49. So the masses to N = 160 say one thing firmly: **the cost of an open neutron layer past
126 bends over** (a layer with no end is out by 3.6 to 5 standard errors within this formula). Where it comes back
they do not say: 169, 200 or 258 depending on the form. The textbook's five with the valence shell term are
indifferent: 2.634 past 126 with 184 in the list, 2.644 without.

**The alpha energies** (NEW; column `qa`; 42 nuclides with N = 161 to 177 and an error under 0.1 MeV, 20 of them
with N = 170 to 177; their masses are evaluators' estimates, the alpha energies carry errors of 0.01 to 0.09 MeV;
the file does not say which qa are measured; none of them was used in any fit). Ours less the file's, MeV:

    end     N 161-177: mean miss  signed    N 170-177: mean miss  signed    slope of the miss with N
    178          0.43    -0.28                   0.49    -0.34                -0.038
    184          0.36    -0.07                   0.39    +0.02                -0.008
    186          0.36    -0.01                   0.38    +0.12                +0.000
    188          0.35    +0.05                   0.38    +0.21                +0.008
    196          0.42    +0.25                   0.53    +0.53                +0.032
    210          0.60    +0.51                   0.93    +0.93                +0.060
    258          0.98    +0.97                   1.60    +1.60                +0.100
    none         1.82    +1.82                   2.67    +2.67

Element 118 with 176 neutrons: file 11.87 +- 0.03; ours 11.25 (end 184), 13.56 (end 258), 14.90 (no end). Element
114 with 176: 9.86 +- 0.03; 9.66, 11.21, 12.31. **Within our formula the alpha energies out to 177 neutrons pick an
end at 186 +- 4**, against 258 or no end by 1.6 and 2.7 MeV where the errors are 0.05: no question of significance.
This is stronger than the write-up's statement (which had only the masses).

**But the same alpha energies do not show a closure at 184** (NEW): the textbook's five terms, with no closure
anywhere, give them to 0.45 MeV (N 161-177, signed +0.09) and 0.50 (N 170-177, signed +0.50); with the valence term
and 184 in the list 0.37 / 0.28 (signed -0.25 / -0.28); without 184 0.44 / 0.49 (signed +0.07 / +0.49). The data lie
between 'with' and 'without'. The measured fall of the alpha energy along elements 114 and 116 is 0.14 and 0.11 MeV
a neutron, which a liquid drop gives by itself.

So, exactly: (1) nothing measured shows a closed layer at 184; nothing can, the last nuclide has 177. (2) Our
formula needs an end near 186 only because its open layer costs about one count a neutron, rising without limit; a
formula with no layer cost past 126 at all (the textbook's) fits the same alpha energies nearly as well. (3) So
Our prediction is not contradicted by the measurements; what is contradicted is this formula's layer term carried
past 126 with no end, or with the series' next end 258. If the places stop at eight, the formula needs a different
statement of what neutrons past 126 cost (for instance: nothing beyond the push and the bits of kind, as in the
textbook's drop), and that statement is the thing to derive. (4) What would decide it: masses or alpha energies
across N = 184. With 184 as a closure our formula has a two-neutron gap of 1.1, 1.8, 3.1 MeV at Z = 110, 114, 120
(the measured closures have 3.6 to 4.7; elsewhere 1.2) and an alpha energy that jumps up by 0.4, 1.3, 2.2 MeV from
184 to 186 neutrons (as polonium's does across 126: 5.4 to 8.9 measured); with no closure the gap is 0.2 to 0.6 and
the alpha energy is level or falls (-0.4 to +0.1). The signature is the jump of the alpha energy between N = 184
and 186 in one chain of elements 110 to 120; the heaviest nuclides known stop seven neutrons short.

## Clean-up findings (question 6; nothing edited)

1. `holodeck/build_table.py` carries a second copy (its own `layers`, `kinds`, `push`, `rim`, `seats`, PAIR, UNIT,
   closures; the comment 'WK_ = 35 is put in' stands above `WK_ = 20 ln 2 D / UNIT`; a dead `KAP = 0.5` and `c = 1.0`).
   Whether the two copies agree was not checked here: importing the builder writes the page. I would make the builder
   import `nucleus.py`, delete its copy, and add one test that the page's numbers are the module's.
2. `test_nucleus.py`: floors and bounds were moved when the formula changed (209 up 1.8 to 2.3; uranium-238 2.0 to
   2.6; most stable of each size 228, 226, 223; beta direction 1843, 1841, 1838; stable with no beta way 207, 206,
   205; beta minus 887, 886, 883; neutron out 15 to 14; one wrong 'last neutron pays' allowed; boron-19 and carbon-22
   bounds to 3 and 7), each with its old value in a comment, which is honest. Several are now slack the other way and
   guard nothing (whole table < 1.85 with 1.69; 16-39 < 3.1 with 2.43), and the docstrings still quote 1.84, 1.81,
   2.26 / 1.84 / 1.92. I would keep the scores in one small file beside the tests (score, date, why it moved), let
   the tests compare against it both ways, and stop loading with the rounding to 1 keV a nucleon.
3. `inner`: weight at its fitted optimum (0.23 to 0.24 against 1/4), upper end 28 sharp (20: 1.77; 50: 2.23), lower
   end idle; gain 0.13 MeV on the table (1.816 to 1.686), paid for by the gaps at 14 and 20 (7.7 and 7.0 against 5.2
   and 4.4) and the beta counts. The textbook's five take the same switch (2.03 to 1.91), so it is something in the
   table (lighter nuclei have stronger layers), not something of ours. I would quote the formula both ways (1.82
   without, 1.69 with) and keep `inner` out of any statement of what the formula is until the doubling is a count.
4. The write-up's 'measured nuclei past 126 reach about 177': masses reach 160.

## Predictions: which failed

1. Reproduction: held, but for two of the write-up's printed gap figures (above).
2. Ledger 'ten or more': held (about 15).
3. Five terms 2.3 to 3.0: held (2.51). **FAILED: 'with a shell correction 1.3 to 1.8, equal to ours or better'**: the
   two I could write give 1.91 and 2.01; ours is better. 'Textbook with shells wins 100 to 208': half: it wins 100
   to 149 and loses 150 to 208.
4. (a) FAILED narrowly on the full table: a_A = 22.20, below my 22.5 to 23.8 (22.88 on the 2457); the agreement with
   10 B(d) is closer than I predicted. (b) held. (c) held, with 6 the largest gap of all and 14, 16 as large as 28,
   which I had not said. (d) held for the measured value (-0.09); the formula itself misses it by 2.9. (e) no
   prediction; P(u) - 1 is not better than P(u).
5. Masses: held (broad minimum, 184 not singled out, no end worst); 'several standard errors for 258 against 184':
   4 with nuclei drawn singly, 1.6 with elements drawn whole. Not predicted at all: the alpha energies to N = 177,
   which are sharp within our formula.

## Slips

- First pass: after the scans the module's cache of bindings was not cleared, so section 4's 'ours' column on the
  line N = Z was printed from the formula with no closures (misses of -20 to -50 MeV). Seen at once (the table's
  mean is 1.69), fixed (cache cleared at every restore), rerun.
- First pass: my layer function for the scan was wrong for N beyond the end; the run-out to N = 186 was redone with
  the module's own list.
- First pass: gaps counted over every triple (2081); the write-up's 2047 are those centred on A >= 16.

## Limits

- Floats and least squares throughout; a comparison with measurement, used as a guide. Nothing here is forced by
  the tower, and no number was fitted into the formula.
- The yardstick's shell terms are two simple ones written here; the published formulas with full shell corrections
  are not computed. The textbook citations (Weizsacker 1935; Bethe and Bacher 1936; the shell model's series; the
  alpha-particle model; the closure expected at 184) are from memory: sources not checked.
- The refits read PAIR and UNIT before the rule of no loss, as `test_nucleus.py` does.
- The bootstrap treats nuclei (or elements) as independent draws; the form of the layer's cost matters more than
  either standard error.
- Which `qa` values past N = 160 are measured the file does not say; the cut 'error under 0.1 MeV' is mine.
- STRUCTURE in this run: only the identity of the series (exact, by hand). Everything else is FIT (the formula, the
  yardsticks) or READING (what each term is said to be).

## What is new relative to which record

No record exists; relative to `notes/NUCLEUS.md` sections 5 to 7: the provenance and errors of the table; the
ledger with each put-in freed (0.05 MeV to gain; about 15 adjusted things); the yardstick (2.51, 2.01, 1.91 against
1.69) and where each wins; that the gap correlation 0.78 is 0.73 for a formula with no closures; a_A = 22.2 to 23.0
against 10 B(d) = 22.24 and the limit of that test; the measured fall 8.0 to 2.7 MeV behind the fourteenth four;
the series as the textbook's (n^3 + 5n)/3; the masses end at N = 160; the scan of the layer's end, with errors; the
alpha energies to N = 177 (end 186 +- 4 within ours; the liquid drop fits them without any closure).

## The one computation I would do next

Take the layer term out past 126 altogether (neutrons past 126 pay push and bits of kind only) and out below it one
closure at a time, with PAIR and UNIT read again: does the formula then stand beside the five terms on the alpha
energies to N = 177 with no end put in? That is the form our prediction needs, and it is a ten-line change.
