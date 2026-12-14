# Run 2585: what breaks both the even-tick repetition and the ring's reflection (the CKM, round two)

Exploring, guessing mode (a construction is a guide, counted with its chance). Code: `physics.particles.mixing_broken`,
test `physics/tests/particles/test_mixing_broken.py`. Reuses `physics.particles.mixing` (run 2581).

## Searched first

`registry.py find CP phase` (5: CRY-157, CRY-350, CRY-351, CRY-837, CRY-848), `find Jarlskog` (16, the old
top-down archive and target templates; none on the package's day), `find thirds order` (0), `find carrier mixing` (0),
`find carriers modulation` (CRY-NEW-197: the tick's carriers are the forces, ranks 1 + 1 + 2 + 4; CRY-1757, CRY-1923),
`find fixed order hand` (BOT-339 presumed: the three thirds of a tick in a fixed order; QUA-127, QUA-137: the body's
cubic and the law of the fixed order under the cube's 48 symmetries), `find CKM third order` (CRY-NEW-395 is the only
hit on the package's tables), `find odd ticks crossed` (nothing on the Dirac tables); `seen.py CP phase CKM` (0),
`seen.py fixed order thirds hand` (0).

What stands and is not repeated: CRY-NEW-395 (run 2581): each Dirac table repeats on every even tick, odd ticks carry
none on the sector's own-charge block; the ring's reflection keeps up and down alike up to one sign a family, so
V = 1 + (2 x 2 rotation) and J = 0; the turn 2/9 only scales, the chronon's turn empties every table, X and gluon give
nothing at second order with one Higgs meeting. CRY-837: a table commuting with the family cycle gives a permutation.
CRY-848: E10 does not fix the complex amounts that would give the CKM.

New here: (1) what the odd ticks carry (the crossed blocks u|Q(-1/3), d|Q(2/3)) and what that does to every first-order
reading (carriers, turns, the doublet read as one object); (2) phases of the thirds on the doublet; (3) the day's
histories with three corners (the Higgs alone, with the X, with the gluon), time-ordered, at the turn 0 and 2/9.

## Fixed before computing the constructions (and before the CKM)

Seen in the exploration before these notes (structure only, no CKM): the odd ticks carry the crossed blocks
u|Q(-1/3) and d|Q(2/3) (a tick swaps weak isospin, so in the frame of an odd tick the doublet's two charges change
places); on the families (1, 2, 3), colour 0, the crossed block equals the own block up to one sign per sector
(+ for up, - for down, with the package's alignment of the doublet by the weak lowering root). Second order with two
meetings of one kind (H H, X X, gluon gluon), day-products and time-ordered: zero on every family block. Third order
(H H H, X H X, H X X, X X H, gluon H gluon, ...): non-zero, and time-ordered the even and odd sums differ.

### The constructions

(a) Carriers. The day on carrier d (`masses.day(M, carrier=d)`, Ramanujan's weights c_d(t)), up on d_u, down on d_d,
    d_u, d_d in {1, 2, 3, 5}: 16 constructions on the own-charge blocks; and the doublet read as one object
    q_j = E_(Q_u(j)) + s_j E_(Q_d(j)) (s_j the alignment sign), on carriers 1 and 2: 4 more.
(c) The odd ticks: the crossed blocks as the sector's table (u|Q_d aligned, d|Q_u): 1 construction a triple.
(b) The thirds. (b1) a character phase e^(2 pi i <a, w_k>/3) on the doublet roots, w_k the eight fundamental weights:
    8 constructions. (b2, a guess, not built from the tick) the hand's phase on the doublet by family, omega^(+j) for
    up and omega^(-j) for down (omega = e^(2 pi i/3), j the family's place), and the reverse; on the partners' tables
    (every right-handed root, the only non-degenerate first-order base): 2 signs x 2 triples = 4 constructions.
(d) Third order: the day's histories with three corners in time order (one corner a tick at most, the later acting
    last, as `feynman.histories`), the corners those of a standing set S at their own amplitude (+-1 as the lifted
    tick carries them, `feynman.standing_corners`), each corner turned by e^(i delta t) at its tick t:
      S in {H, H + X, H + gluon, H + X + gluon}                                          4
      reading: the three-corner term alone; the day up to three corners (one + three);
               the whole day prod_t (1 + A(t)) at the corners' own amplitude               3
      delta in {0, the thirds' turn 2/9 = alpha omega at u = 1/3 (hand_pairing.rule_delta('leptons'))}   2
      triples (1, 2, 3), (1, 2, 4); rows the families' own singlets or every singlet (partners)        2 x 2
    96 constructions. The table of a sector is its own-charge block (u|Q(2/3), d|Q(-1/3) aligned), as in run 2581.

## Predictions (written before the constructions were computed)

A1. Carriers on the own blocks: the up (down) table is Sigma_(t even) c_d(t) times the bare table: 15, 15, 0, 0 for
    d = 1, 2, 3, 5. So V is the bare V (blockwise, |V_ud|^2 = 1/9 on (1, 2, 3)) or there is no table: 0 new V of 16.
A2. The doublet object on carrier 1 gives up 2 x bare and down 0; on carrier 2 up 0 and down 2 x bare (if the crossed
    block is the own block up to + for up and - for down on every family and colour, as seen on one). So up lives on
    the steady carrier and down on the carrier of two; no V with both.
C1. The odd ticks: the crossed table is +-1 times the own table on every triple, colour and partner set: V as bare.
B1. Character phases: the doublet's two charges differ by the W root, the same for every family, so the relative
    phase of up and down is one number: V changes by one overall phase, |V| and J unchanged (J = 0). 0 new V of 8.
B2. The hand's phase (guess): J non-zero, of order 0.01 to 0.1; |V| as the partners' but mixed; no hierarchy.
D1. Third order breaks the even-tick repetition (the three-corner table is not a multiple of the bare table) and,
    time-ordered, the ring's reflection (no exact 1 in V): most of the 96 give a full V.
D2. At delta = 0 every table is real: J = 0 exactly. At delta = 2/9: J non-zero in most (that would be the first
    CP phase from the package's own day), of order 1e-2, not 3e-5.
D3. No hierarchy: |V_us| of order one in most; over all the full V, 0 to 2 hits of |V_us| = lambda within 2 errors
    by chance, and the count of magnitude hits within 3 errors near the chance expectation (6 x error a magnitude).

## Order kept

The construction tests (odd ticks, carriers, doublet object, character phases, the fixed list of 96 + 4, the match
with `feynman.histories`, second order, the repetition, the real day) were written first and seen red (ImportError),
then the module; they passed before any CKM value was compared. The tests of what was found (the last four) were
written after computing and state the values found.

## Results (computed, `physics.particles.mixing_broken`; every value below is asserted in the test)

### (c) The odd ticks, and why every first-order reading is dead

A tick swaps weak isospin, so in an odd tick's frame the doublet's two charges change places: every even tick carries
the own blocks u|Q(2/3), d|Q(-1/3) and no crossed one, every odd tick the crossed blocks u|Q(-1/3), d|Q(2/3) and no own
one (`half_profile`, all 30 ticks). With the doublet aligned by the weak lowering root (s_j = eps(w, Q_u)):

$$ M^{\rm odd}_u = +M^{\rm even}_u, \qquad M^{\rm odd}_d = -M^{\rm even}_d $$

on every triple, every colour, the four families and all five places with every right-handed root (exact signs).
So the whole first-order day is spanned by one table per sector: a time weighting f(t) gives
M_s = (Sigma_even f + sigma_s Sigma_odd f) M_s^even, one number a sector, and V is the bare V or there is no table.

### (a) The carriers

On the own blocks the table on carrier d is Sigma_(t even) c_d(t) / (DAY/2) times the plain one:
c-sums 15, 15, 0, 0 for d = 1, 2, 3, 5 (`carrier_factors`). Up and down on any pair of carriers: 16 constructions, the
bare V (blockwise, |V_ud|^2 = 1/9 on (1, 2, 3)) in 4, no table in 12. The doublet read as one object
q_j = E_(Q_u(j)) + s_j E_(Q_d(j)):

$$ \text{carrier } 1:\ M_u = 2M_u^{\rm bare},\ M_d = 0; \qquad \text{carrier } 2:\ M_u = 0,\ |M_d| = 2|M_d^{\rm bare}| $$

Up lives on the steady carrier and down on the carrier of two (exact): the two sectors are read on different carriers
by the structure itself, and still no V, because each carrier holds one sector only.

### (b) The thirds

(b1) A character e^(2 pi i <a, w_k>/3) on the doublet roots, each of the eight fundamental weights: the relative phase
of a family's down and up roots is e^(2 pi i <w, w_k>/3) with w the W root, the same for every family; block weights
unchanged in all 8 (exact). A phase that is a character of the roots cannot give a CP phase between up and down.
(b2, the guess) omega^(+-j) on up and omega^(-+j) on down, on the partners' tables: full V in all 4;
J = +-0.05531 on (1, 2, 4) and J = 0 on (1, 2, 3); |V_us| = 0.8049 on (1, 2, 4).

### (d) Three corners

Second order with two meetings of one kind (H H, X X, gluon gluon), time-ordered: zero on every family block (exact).
Three corners break the even-tick repetition: the three-corner table is not a multiple of the bare one, residual
|T - cE|/|T| = 0.45 to 1.0 (H, H + X) and 0.07 to 0.23 (with the gluon). The three-corner term agrees with
`feynman.histories`' amplitude with three corners after DAY ticks (three start roots checked).

What survives the break, found and not predicted:
- The up table on the families' own singlets keeps singular values (0, x, x) in every construction but the whole day
  with the X standing (40 of 48); on (1, 2, 3) it is antisymmetric in its two family indices, u_i|Q_j = -u_j|Q_i, so
  its singular values pair (a complex antisymmetric 3 x 3 has spectrum (0, x, x)). V undefined there.
- With every singlet as a partner V keeps an exact 1 (the ring's reflection keeps a shared state) in 44 of 48; the
  four without it (whole day with the X at the turn 2/9) still have J = 0 (|J| < 1e-16).
- J != 0 in exactly four of the 96 (the whole day prod_t (1 + A(t)) with the X standing, at the thirds' turn 2/9, on
  the families' own singlets):

| standing set | triple | J | \|V\| rows u, c, t |
|---|---|---|---|
| H + X | (1, 2, 3) | -0.02252 | [0.6456 0.4455 0.6202] [0.1216 0.7676 0.6293] [0.7539 0.4608 0.4683] |
| H + X | (1, 2, 4) | +0.04038 | [0.8461 0.3639 0.3896] [0.4403 0.3546 0.8249] [0.3006 0.8613 0.4096] |
| H + X + gluon | (1, 2, 3) | -0.004063 | [0.9675 0.2463 0.0565] [0.2155 0.8936 0.3938] [0.1319 0.3753 0.9175] |
| H + X + gluon | (1, 2, 4) | +0.007019 | [0.9715 0.0714 0.2261] [0.1538 0.6681 0.7280] [0.1804 0.7406 0.6472] |

  This is news: the first non-zero Jarlskog invariant from the package's own day. It needs all three: the X standing
  (it breaks the up sector's antisymmetry), the whole day (all orders; the three-corner term alone keeps the pair),
  and the turn (a real day gives J = 0 exactly). Its size, 0.004 to 0.04, is 130 to 1300 times the measured 3.12e-5.

### Against the 2024 fit (lambda 0.22501 +- 0.00068, A 0.826, rho-bar 0.1591, eta-bar 0.3523, J 3.12e-5)

- Full V in 60 of 100 (56 of (d), 4 of (b2)). lambda = |V_us| within 2 errors: 0 (0.16 expected by chance, |V_us|
  uniform on [0, 1], window 4 x 0.00068 a V); within one per cent: 0 (0.27 expected).
- Closest |V_us| = 0.2376 (the whole day with H + X at the turn 0, (1, 2, 3), J = 0, A = 3.15), 18 errors and 5.6 per
  cent off; next 0.2379 (H + gluon, (1, 2, 4), partners, A = 0: a shared state).
- Magnitudes within 3 errors: 1 of 540 (|V_ub| = 0.0040 in a V within 0.009 of 1: H + X + gluon, whole day, 2/9,
  (1, 2, 4), partners), against 1.28 expected by chance (6 x error, summed over the nine, times 60).
- The one V with the CKM's shape of a diagonal and a falling first row is H + X + gluon, whole day, 2/9, (1, 2, 3),
  own singlets: |V_us| 0.2463 (9.5 per cent, 31 errors), |V_cb| 0.394 (A = 6.5), J = -0.0041. A guide to where a
  CP phase lives, not a hit.
- J: 0 (54 V) or 0.004 to 0.055 (6 V): none within a factor 100 of 3.12e-5.

## Predictions against results

A1 held (exact: 15, 15, 0, 0). A2 held (exact; the down sign is the alignment's). C1 held on every triple, colour and
partner set. B1 held (exact). B2 held in part: J non-zero on (1, 2, 4) (0.055), but J = 0 on (1, 2, 3) (not
predicted). D1 held for the repetition (all residuals > 0.07); FAILED for the reflection and the degeneracy: the
reflection's shared state survives 44 of 48 partner constructions, and the up sector's pair (antisymmetry on
(1, 2, 3)) survives 40 of 48 own-singlet ones, so only 60 of 100 give a full V and only 16 of those lack the shared
state. D2 held at turn 0 (J = 0 exactly); FAILED at 2/9: J != 0 in 4 of 48, not in most; its size 0.004 to 0.04 as
predicted (order 1e-2). D3 held: no hierarchy, 0 lambda hits (0.16 and 0.27 expected), 1 magnitude hit (1.28 expected).

## The count

- Constructions: (a) 16 + 4, (c) 2, (b1) 8, (b2) 4, (d) 96: 130. Full V: 60 ((d) 56, (b2) 4); bare V or no table by
  an exact statement: 30; V undefined (the up pair): 40.
- lambda: 0 hits at 2 errors (0.16 expected), 0 at one per cent (0.27 expected). Magnitudes: 1 of 540 within 3 errors
  (1.28 expected). J: 6 of 60 non-zero, none near the measured value.
- Exact statements found (asserted in the test): the odd ticks carry the crossed tables, equal to the own ones up to
  + (up) and - (down); every first-order time weighting is one number a sector; the doublet object puts up on the
  steady carrier and down on the carrier of two; a character phase moves V by one phase; two meetings of one kind
  never reach a Dirac table.

## Slips

- An exploration helper bound its rows late (a closure in a loop) and showed the up rows as the down ones; caught and
  rerun before the notes were written.
- The test of the crossed tables first asked for the families' own singlets on all five places; the set-aside place
  k0 has no singlet pair of its own, so all five places are tested with every right-handed root only.
- The repetition test first asked for a residual above 0.1, a threshold with no reason behind it; the gluon sets give
  0.07 (up); lowered to 1e-2 (the statement is that the residual is not zero).
- The antisymmetry check first compared with an absolute tolerance on entries of size 1e9; now relative.

## Limits

- The whole day prod_t (1 + A(t)) is read at the corners' own amplitude (+-1 as the lifted tick carries them), far
  from small (entries up to 1e16); at a small amplitude g it reduces to the first order and V to the bare one. The
  weight of the X's and the gluon's corners against the Higgs' is the same unit; any other weight would be a put-in.
- Time order as `feynman.histories` (the line ticks, then may meet; the frame of tick 0 last). The reversed order,
  the other hand, was not computed.
- The turn: 0 and 2/9 only; the sectors' own rule_delta values (546/2209 up, 650/2601 down) and the hand phase on the
  tick's thirds as partial products of the nine reflections were not tried.
- Fifth order alone, and the two-Higgs doublets H_u, H_d standing separately (masses.standing_doublets), were not
  tried.

## For the coordinator

- Register `"physics.particles.mixing_broken": "application"` in `physics/sides.py` (it reads particles.masses,
  particles.mixing, particles.hand_pairing and modem.modulation); test_sides fails on those reads until then.
- Put-ins: none read from config. THIRDS = 3 (a cube root of one), SHARED_TOL numerics.
- Tests: `test_mixing_broken` 14 ok (6 s); test_numbers ok; test_config ok.
