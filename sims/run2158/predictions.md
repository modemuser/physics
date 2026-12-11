# run 2158: predictions, written before any computation (9 Dec 2026)

Subject: sections 5 (shell gaps), 6 and 7 of notes/NUCLEUS.md: the binding formula of src/python/physics/nucleus.py against the
IAEA ground-state table, with a referee's eye. Nothing is fitted to make a result; the textbook formula is fitted here
only as a yardstick. All numbers are floats (a comparison with measurement, as a guide), not exact arithmetic.

Searched first (registry.py find, seen.py; 'binding energy', 'nucleus', 'helium', 'semi-empirical', 'magic', 'nickel',
'drip line', 'mass formula'): no record of a nuclear binding formula. On file: STA-047 (Newton's binding energy of two
bodies, another subject), MAT-088 (parked outline 'the atomic nucleus', nothing checked), CRY-158 / CRY-491..493 (the
old target archive: Yukawa deuteron on an FCC net, Bohr-Wheeler, a Weizsacker 'shape, not a result' in Lean),
CRY-1570 (helium from the cold start: another subject), CRY-1834 (run 2153: the eight places; the first record made
from NUCLEUS.md). No diamond for binding energies, magic numbers, nickel-56 or the drip line. seen.py finds only
notes/DECK-PLAN.md's own sections.

1. Reproduction. 23 of 23 tests; mean miss 1.69 MeV over 2540; the wave -0.10, +1.09, -1.30, -0.70, +1.90; gaps
   0.78 and 0.58 over 2047; past 126 neutrons 2.45 / 2.89 / 4.49 (with PAIR and UNIT read again each time). I expect
   all to reproduce to the digits printed. The file's own errors: far below 0.1 MeV for most nuclei; the loader's
   rounding to 1 keV a nucleon (up to 0.13 MeV at 260 nucleons) is larger than the measurement error.
2. Ledger. I expect the effective number of adjusted things to be ten or more, not two: the two fitted numbers, the
   closures (a list read off the table), LAYER = 1/4, inner (a switch and its range 8..28), the closing-together
   half, odd's 3 x rim, one pair left out, the 20 of the bit, the smooth pair count's three fitted numbers.
3. Yardstick. Textbook formula with five terms fitted on the same 2540: mean absolute miss 2.3 to 3.0 MeV, so ours
   (1.69) is better than the bare five terms by about 1 MeV. With a shell correction fitted on the same closures
   (two more numbers): 1.3 to 1.8 MeV, equal to ours or better. Ours wins below 16 nucleons (helium-4 exact, the rule
   of no loss); the textbook with shells wins between 100 and 208. Not sure about the heavy end.
4. Fit-free. (a) asymmetry coefficient read by the textbook fit: 22.5 to 23.8 MeV against our 10 B(d) = 22.24: within
   6 per cent. (b) nickel-56 is the top of B/A on the line N = Z in the measured table: yes. (c) the measured
   two-neutron gaps up to N = 40 are largest at 8, 20, 28, with 14 and 16 showing and 30 not. (d) beryllium-8 less two
   helium-4 is zero within 0.1 MeV (one pair left out). (e) I do not know whether the measured excess of the N = Z
   fours over their units goes as P(u) - 1.
5. 184. Scanning the end of the layer after 126 with PAIR and UNIT read again: a broad minimum between about 170 and
   210, 184 not singled out; 'no end' clearly worst. The difference 184 against 258 past 126 neutrons will be several
   standard errors by bootstrap, but it measures the layer's shape (the curvature of s x), not a closure.
6. Clean-up: nothing to predict.

Aside to check by hand, not a prediction of the run: the series 2 [C(m,3) + m - 1] looks to me like the textbook
series (n^3 + 5n)/3 of the closures with the spin-orbit level brought down (from memory; source to be checked).
