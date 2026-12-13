# run2378: disciplined numerology: the modem's alphabet, hits and their chance

## Searched first
CRY-NEW-163 (put-ins left: alpha_em, m_p/m_e), CRY-NEW-35, CRY-NEW-23, CRY-1882 (failed hunts for 1/137 in counts), the
config's m_p/m_e = 6 pi^5 (13 Dec, a count match).

## What is built (modem/numbers.py)
The alphabet, declared before any target: a rational a/b with a, b from the structure's integers (1 to 12, 16, 24, 30,
60, 120, 240, 248) times pi^i phi^j e^k sqrt2^l sqrt3^m, |exponents| <= 5. Size of an expression = sum of |exponents|
+ (a > 12) + (b > 12) + (b > 1). For a target and a tolerance: the hits, smallest first; and their chance: the share
of random targets (the true one times e^t, t uniform in +-1) that get a hit as small or smaller within the same
relative tolerance.
## Predictions
N1. m_p/m_e: 6 pi^5 is the smallest hit within 2e-5; its chance below 1 per cent.
N2. 1/alpha(0) (137.035999, tolerance 1e-6): no hit of size <= 8 (the alphabet's integer powers cannot make Wyler's
    fourth roots); chance-level hits only at looser tolerance.
N3. 1/alpha(M_Z) (127.951, tolerance 1e-4): 128 = 2^7 is not in the alphabet as written (needs a = 128 > 248? no: 128
    is not one of the integers); hits of small size exist, chance high (the tolerance is loose).

## Results (out.txt; modem.numbers table, hits, chance; test test_modem.test_the_modems_numbers_and_their_chance)
Alphabet: 938,401 expressions of size <= 8.
    m_p/m_e within 2e-5:  6 pi^5 (size 5, -1.9e-5): chance 0.017.  12 phi e^4 sqrt3 (size 6, -3.1e-6): chance 0.050.
    1/alpha(0) within 1e-6: no hit.   Within 1e-4: 9 pi phi^4/sqrt2 (size 6, -1.6e-5): chance 0.68 (noise).
    1/alpha(M_Z) MS-bar within 1e-4: 11 pi phi^2 sqrt2 (size 4): chance 0.15 (noise).
    sin^2 theta_W(M_Z) within 2e-4: (8/9) e^-1 / sqrt2 (size 3): chance 0.27 (noise).
N1 HELD in part: 6 pi^5 is the smallest hit, but its chance is 1.7 per cent, not below 1 per cent: a modest signal.
N2 HELD: nothing within 1e-6 for 1/alpha(0); at 1e-4 everything is chance. N3: as written it was muddled; 128 = 2^7 is
not in this alphabet (sqrt2^14 is beyond the powers); the hits at M_Z are chance.
Reading: of the pure-number put-ins only m_p/m_e = 6 pi^5 stands above chance in this alphabet, at about 1 in 60. The
fine-structure constant does not come out of the alphabet by itself at any useful tolerance: it needs the route of
runs 2372 to 2377 (the machine's 1/128 and the modem's screening).
Not counted: equal values written several ways (6 pi^5 = 3 pi^5 sqrt2^2) inflate the list, not the chance (the chance
counts values within the tolerance, any of them).

## Also in this commit
config mass_ratio_mp_me = 6 pi^5 (a count match; measured 1836.15267, 1.9e-5 off). Its tests: twobody repinned to
1 + 1/(6 pi^5); hydrogen's audit repinned (2.4631 per cent against 6 pi^5). The change exposed a solver slip: Lanczos
asked for exactly 5 states dropped one of the three degenerate 2p states (matter.atom.net_atom_states) and one odd state
in thermo.boltzmann's linear states; both now solve three extra states and keep the lowest.
