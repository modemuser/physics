# Run 2779: the electron's mass the same way as the proton's, on one seesaw

Branch run/2779 from cloud (aea004aa). Budget 90 min, one round.

The owner, 17 Dec: "Why can't we get the electron mass the same way as we got the proton's mass? And especially remember
our seesaw. In a way, the electron is the opposite of the proton. They are on the same seesaw."

## Searched first

- `registry.py find`: "electron alpha_G", "seesaw electron proton", "electron reading point", "alpha_G electron",
  "electron Planck": no record. "m_p/m_e": 14 records: CRY-NEW-562 (run 2778, the mass scale: m_p = m_P sqrt(alpha_G)
  green at 4.3e-6, m_e only through 6 pi^5), CRY-NEW-178 (run 2391: the proton and the electron are mirror roots of equal
  weight, own day 15 each, m_p/m_e = 1 in the machine, the 1836 is binding), CRY-NEW-165 (withdrawn: the ten-ball 6 pi^5),
  CRY-NEW-164 (6 pi^5 the smallest alphabet hit, chance 1.7 per cent), CRY-NEW-171 (hostile read, 6 pi^5 off the list),
  CRY-NEW-163 (the 1/alpha route cannot fix m_p/m_e), CRY-NEW-23 (single-k eigenvalue ratios miss 1836). "seesaw":
  CRY-NEW-285 (m^2 = 4 E_e E_o on the 200 matter roots, antiparticles equal mass), CRY-NEW-287 (open: bare seesaw masses
  give O(1) ratios), CRY-NEW-280 (gravity's charge E = E_e + E_o rank 2, even on all 240 roots), CRY-NEW-342 (a holon's
  swing u, -u), CRY-NEW-343/344/345/346 (G = 1 in the holon's counts, 10^40.5 too strong; alpha_G a power of two
  pi-free; the halvings put in).
- `seen.py`: "seesaw electron", "electron alpha_G", "m_p m_e": nothing; "1836": 113 lines, all in the records above and
  run 2777/2778.
- Package: `screening.gravitational_coupling_read_by_the_proton(u, mu, pairs, w_mass)` (run 2760) is the function the
  proton's alpha_G comes from; scoreboard `_alpha_g_over_proton_squared` uses the bare `tick_laws.gravitational_coupling`.
  `seesaws.electron(k) = -proton(k)`.

New here: the proton's function given the electron (its root, its charge, its reading point, the opposite point); the
seesaw read three ways (a pivot, the seesaw mass 4 E_e E_o, alpha(u) at the two ends); where on the projection the
function would have to read the electron.

## What the function takes from the particle (read before predicting)

    alpha_G(u) = alpha_em(u) 2^-120 x (1/alpha(0)) / (1/alpha(0) - S),    alpha_em(u) = (1 - u^2)/120,
    S = (1/3 pi) q^2 x (one turn) = 2/3 q^2,   q^2 = 1 (the line `unit = 1.0`, "the proton's charge squared")

The pairs, mu = M_Z and M_W are the same for every reader (they read alpha(0)). The particle enters only through u (a
global setting, reading_share, not the proton's root) and q^2 = 1 (a literal). Nothing of the proton's root is read.

## Predictions (by hand, before computing)

P1. The same function given the electron returns the proton's alpha_G exactly: q_e^2 = q_p^2 = 1, and alpha_em(u) is
    even in u, so u -> -u (+1/4 for -1/4) changes nothing; the conjugate charges change nothing (q^2). So
    m_e = m_P sqrt(alpha_G(e)) = m_p, 1836 times CODATA's m_e. An expected failure.
P2. Any even reading of the seesaw gives ratio 1: the seesaw mass m^2 = 4 E_e E_o is equal on r and -r (CRY-NEW-285,
    "antiparticles equal mass"); gravity's charge E is even (CRY-NEW-280). The proton root and its opposite have one
    m^2. (b) gives 1.
P3. (c) alpha(-1/4) = alpha(+1/4) = 1/128: ratio 1.
P4. The pivot (a): log2(m_p m_e/m_P^2) = -137.835 = 2 log2(m_p/m_P) - log2(m_p/m_e); it carries the 1836 it is meant to
    explain. Near -1/alpha(0) = -137.036: 0.80 bits off (a factor 1.74 in m_e). Near -138 = -(128 + 10): 0.165 bits
    (a factor 1.12 in m_e). Neither is forced; both expected failures.
P5. For the function to give the electron at all, alpha_em(u_e) = alpha_em(u_p)/1836^2: 1 - u_e^2 = (15/16)/1836^2
    = 2.8e-7, u_e within 1.4e-7 of -1 or +1: the edge of the projection, not a reading point. On the Mercator
    (u = tanh phi, 1 - u^2 = 1/cosh^2 phi) m_p/m_e = cosh phi_e/cosh phi_p, phi_e about 8.2. A guide only.
P6. m_e in kilograms at G's precision: no new route here; m_p/6 pi^5 stays 2.3e-5 off (run 2778).

## Tested

Tests written first and seen red (`src/python/physics/tests/modem/modulation/test_one_seesaw.py`, LEVEL 1, 13 tests; the
two green ones FAIL on the missing `mass_scale.coupling_read_by` and `pivot_exponent`). Then the code:
`screening.gravitational_coupling_read_by_the_proton` takes an optional `charge_squared` (the proton's literal 1 unless
given; default behaviour unchanged); `physics/modem/modulation/mass_scale.py` gains coupling_read_by (the proton's function
given a root's q^2 from the labels), own_swing, seesaw_mass_squared, pivot_exponent, reading_for_coupling (the last marked
"ansatz: gravity_halvings" and added to that Setting's used_by). Every expected failure checked to fail by AssertionError
(identity decorator). Module registered in run_all and in the letter's group "Units: the tick, the bit and the mass
scale" (now 27); eleven Appendix B rows; tools/paper_counts.py rerun (444 targets, 120 modules).

## Results

2 green, 11 expected failures.

### 1. The same way

    alpha_G(reader) = alpha_em(u) 2^-120 x (1/alpha(0)) / (1/alpha(0) - (2/3) q^2),   alpha_em(u) = (1 - u^2)/120

    root                         label   q    sides (E_e, E_o)   own swing u   m^2 = 4 E_e E_o
    proton(k)  (1,2,2,3,3,3,2,1)  Lbar  +1        (6, 9)            -1/5            216
    electron(k) = -proton(k)      L     -1        (6, 9)            -1/5            216
    dictionary's e                e     -1        (3, 3)              0              36

- Proton through its root (q^2 read from the label): m_P sqrt(alpha_G) = m_p (1 + 4.30e-6), within G's share 1.12e-5:
  GREEN (the same number as run 2778, now read from the root).
- Electron at the reading point u = -1/4: m = 1836.16 m_e. At the opposite point u = +1/4: 1836.16 m_e. At its own
  swing u = -1/5 (alpha_em = 1/125): 1858.2 m_e. All expected failures. [P1 held]
- Why: the function takes from the reader only q^2 and u^2. The seesaw's flip r -> -r keeps both; the electron gives
  the proton's alpha_G back. "The opposite root has the same counts" (CRY-NEW-178), now through gravity.

### 2. The seesaw

- (a) The pivot: log2(m_p m_e/m_P^2) = -137.835 = 2 log2(m_p/m_P) - log2(m_p/m_e) = -126.993 - 10.843 (green, an
  identity: a pivot at a count holds log2 1836 already). P = sqrt(m_p m_e) = 21.9 MeV = m_P 2^-68.918, no scale of the
  package. P^2 = m_P^2 2^-(1/alpha(0)) with the package's 137.058: m_e 1.71 times CODATA's (0.78 bits). P^2 = m_P^2 2^-138:
  0.89 times (0.165 bits), and the 10 has no source. Both expected failures. [P4 held]
- (b) m^2 = 4 E_e E_o = 216 at both ends: m_p/m_e = 1. Against the dictionary's e (m^2 = 36): sqrt 6 = 2.449. Expected
  failures. [P2 held]
- (c) sqrt(alpha_G(-1/4)/alpha_G(+1/4)) = 1. Expected failure. [P3 held]

### 3. m_p/m_e

The package has only 6 pi^5 = 1836.1181, 1.88e-5 below CODATA's 1836.15267343(11): an expected failure at CODATA's
precision, a count match (CRY-NEW-164, -171).

### 4. Where the function would read the electron

The bare function gives CODATA's m_e at 1 - u^2 = 2.794e-7, u = 1 - 1.40e-7, phi = atanh u = 8.238: the projection's
edge, none of the package's points (0, -1/4, +-1/5, +-7/8). [P5 held] With m proportional to sqrt(1 - u^2) = 1/cosh phi,
m_p/m_e = cosh phi_e/cosh phi_p, and phi_e - phi_p = 7.983, near 8 (E8's rank): a guide seen here, written as a target
(cosh(phi_p + 8)/cosh phi_p = 1863, 1.5 per cent high): expected failure. Not a mechanism.

### 5. m_e in kilograms

No new route: m_p/6 pi^5 stays 2.31e-5 off (run 2778's expected failure). [P6 held]

What this says: every reading of the package that the electron can be given is even under the seesaw's flip (gravity's
charge E(a) = E(-a), CRY-NEW-280; q^2; 1 - u^2; 4 E_e E_o). On one seesaw the two ends cannot differ under an even
reading. The 1836 needs either a reading odd under r -> -r (one that tells the ends apart, as the shares (alpha, omega)
swap to (omega, alpha)), or the proton read off the seesaw, as three quarks, binding (CRY-NEW-178).

What is put in: nothing new. gravity_halvings, gravity_full_turn, reading_share (ansätze, already in the ledger); the
pivots 2^-(1/alpha), 2^-138 and the 8 Mercator units are guides, written as expected failures, not put in.

## Slips

- Two reasons were written before computing and were off: the proton at its own swing is 1.2 per cent heavy (I wrote
  1.9), and the 1/alpha pivot gives 1.71 (I wrote 1.74, with CODATA's 137.036 instead of the package's 137.058). Fixed.
- test_procedure caught the new module missing from run_all; registered.
- The system python3 lacks sympy; tools/paper_counts.py --check must run with the repository's .venv/bin/python.

## Limits

- Only the readings the package has were tried: the proton's alpha_G function, the seesaw mass, alpha(u). An odd reading
  was not built (it would be a new step, an ansatz).
- The electron's root here is the slot's (L, a doublet); the dictionary's e (a singlet) was tried in (b) only.
- Not in Lean; no hostile read; no site work.
