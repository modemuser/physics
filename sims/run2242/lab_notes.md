# Run 2242: is the machine a local hidden-variable model? C-02 (Bell) against the amplitude layer

Written before anything was run (sections "Searched", "Tested", "Predictions"); results below them.

## Searched first

- `registry.py find`: "Bell singlet" (0 at half), "CHSH Tsirelson" (CRY-097), "Hopf dictionary" (0),
  "one i" (306, broad); `seen.py`: "Bell" (H-136, H-010, H-079, CRY-170), "envariance" (CRY-2026..2028,
  CRY-2062), "singlet Hopf" (run 2220). Records read in full: CRY-097, CRY-100, CRY-170, CRY-854, CRY-857,
  CRY-860, CRY-1317, CRY-2006, CRY-2007, CRY-2026, CRY-2028, CRY-2030, CRY-2037, CRY-2039, CRY-2041,
  CRY-2046, CRY-2047, CRY-2051, CRY-2057..2066, QUA-089, QUA-096, QUA-122, CRY-692, CRY-778, CRY-785.
  `SPINE-INDEX.md` block `bell` (HL-58). `notes/open-source/CHALLENGES.md` C-02; the article L660-712,
  the note L40/L107, the letter L43/L188/L192. Run 2220's lab notes (sections A-N).
- What is already on file and is NOT redone here as new:
  - P3's difference channel on two chronons is det[chi1 chi2] S (CRY-2006, run 2202; CRY-2037 A).
  - The Hopf reading gives (1 - xy a.b)/4 (CRY-2037 D); local detector meetings as controlled flips give
    the same law and marginals 1/2 (run 2220 N); without the one i P3's real difference D gives
    E = -a1b1 - a3b3, with the one-i half giving -a.b (run 2220 H); CHSH 2 sqrt2 in all three (H).
  - Any local rule on the hidden ripples is at most 2 (CRY-2046); the joint rule at the meeting
    overshoots Tsirelson (CRY-2059); the hidden part only gates whether a reading happens (CRY-2058).
  - The dictionary is forced given premise (E) (CRY-2064); QUA-122 is Bell's bound on a net, with its
    hypotheses named (local steps, settings entering at their own place, equal weights for the past).
- What is NOT on file (the gap this run fills): which of Bell's hypotheses the amplitude machine drops,
  stated exactly (Jarrett's split: factorisability = parameter independence + outcome independence,
  plus measurement independence); whether the singlet's law is a put-in beyond Born's rule on the joint
  lines; whether put-ins (1) and (2) of CRY-2037 are needed for CHSH > 2 or only for the exact form
  -a.b in the lab's directions; how CRY-2064 splits put-in (1).

## Tested, and why

C-02 (H-136, not evaded) says the singlet's law is "put in at the reading". Bell's theorem bounds
models in which the joint chance factorises over a variable lambda whose weight does not depend on the
settings. The machine's amplitude layer (chronons as vectors with the one i; the event of two as a
linear, unitary map; turns unitary) is not obviously such a model. Test:

T1. P3 forces the pair out of the product set: the difference output of chi1 (x) chi2 has Schmidt rank 2
    whenever chi1 and chi2 are not parallel (closure of the state space under P3 needs non-product
    vectors). Over C (one i) and over R (no one i).
T2. Jarrett's split on the machine with lambda = the pair's amplitude: measurement independence (the
    source's vector does not depend on the settings), parameter independence (marginals, exact for all
    far turns), outcome independence (fails at a = b). For product vectors all three hold and the law
    factorises (so CHSH <= 2).
T3. Local detector meetings as unitary pre-measurements with ANY orthogonal records (not only the
    controlled flip): the joint record law is (1 - xy a.b)/4; B's record's state is the same whatever A
    did (turn, meeting, or nothing).
T4. Born on the joint record lines: the four product lines of a pair; every point of the 4-simplex is
    the line weights of some pair vector (so CRY-2041's Cauchy step applies verbatim on C^2 (x) C^2).
T5. Put-in (1) split by CRY-2064: (1a) chronon -> modem sphere is Hopf (forced, given (E)); (1b) the
    modem sphere -> E12's directions, the same at both ends. Any O(3) mismatch M at B gives
    E = -a.(M b); max CHSH (Horodecki) is 2 sqrt2 for every M. With the real D (no one i) also 2 sqrt2.
    So neither (1b) nor (2) is needed for CHSH > 2; both are needed for the form -a.b.
T6. Pure pair vectors cos l|00> + sin l|11>: outcome independence for all settings iff sin 2l = 0 iff
    max CHSH = 2 (Gisin's theorem, from memory; the CHSH value is CRY-1655 in Lean).

## Predictions (before running)

- P1: d = det[chi1 chi2] S exactly; coefficient matrix rank 2 iff det != 0; over R (H (x)_R H) the
  difference output has real rank 2 or 4, never 1. Confident.
- P2: PI exact for all settings (marginals 1/2); OI fails (P(+,+|a,a) = 0 vs 1/4); MI by construction.
  For product vectors P factorises identically. Confident.
- P3: any pre-measurement with orthogonal records gives the same joint record law; B's reduced state
  independent of A's operation. Confident.
- P4: simplex covered (trivial). Confident.
- P5: max CHSH = 2 sqrt2 for every M in O(3) (singular values of -M all 1) and for diag(-1, 0, -1).
- P6: max CHSH = 2 sqrt(1 + sin^2 2l), factorisation iff sin 2l = 0.
- Verdict predicted: the machine's amplitude layer is not a local hidden-variable model; it drops
  outcome independence (Bell's local causality) at P3's difference output, keeps no signalling and
  measurement independence; under QUA-089 read literally (marks only where records meet; far places
  turn and pre-measure unitarily) it drops single outcomes at a far place before the records meet.
  The singlet's law is not a put-in beyond Born on the joint lines. C-02 narrowed to squashed as a
  "law put in"; what remains are the quantum layer's own premises, plus one structural debt: the pair's
  joint amplitude is not a function of the two chronons' counted roots (Bell forbids it), so the
  counted layer is not the whole state of the machine.

---

## Results (run.py -> out.txt; run_t8.py -> out_t8.txt; all exact in sympy unless said)

- **T1** [exact] d = det[chi1 chi2] S identically; coefficient matrix det = det^2/2, so Schmidt rank 2
  iff det != 0. Over R the difference output p (x) q - q (x) p is a rank-2 bivector, never a product.
  So P3's difference output is never in the product set: closure of the pair's states under P3 needs
  non-product vectors (the pair's state is one vector of the product space, made at the event).
- **T7** [exact] |det|^2 = (|chi1|^2|chi2|^2 - h1.h2)/2: with the one i the inputs enter only the RATE of
  the difference channel; the normalised output is S for every input. So any common past of the
  inputs with the settings (the one start, CRY-2047/2050) reaches only a gate, which cancels in
  normalised correlators (CRY-2058's argument): measurement independence holds for the pair's vector
  exactly, with no assumption on the start.
- **T8** [exact per case; 200 random integer inputs] With no one i (each chronon its own i, tensor
  product over R, Hopf readings A_n = -L_i R_n, which commute with L_i (x) L_i so the sectors do not
  mix): the one-i sector of the difference output is exactly the singlet (T = -1) in all 198 cases
  where it is non-zero, but its share is between 0 and 1/2 and depends on the inputs (its weight is
  |det_C|^2, the rest is the conjugate sector, whose state depends on the inputs). Max CHSH of the
  whole output: from sqrt2 to 2 sqrt2, above 2 in only 118 of 200 (e.g. 37 sqrt2/31 = 1.688 for
  inputs (1,2,0,-1), (3,0,1,1)). The one i is what makes P3's difference output a fixed state,
  the singlet, and with it the violation for every input.
- **T2** [exact, symbolic a, b on the sphere] P(x,y|a,b) = (1 - xy a.b)/4; P(x|a,b) = P(y|a,b) = 1/2
  (parameter independence); P(x,y) - P(x)P(y) = -xy a.b/4 (outcome independence fails, e.g. a = b:
  0 against 1/4); for every product vector u (x) v the law factorises identically.
- **T3** [exact, 12 setting pairs x 2 record unitaries] Each chronon turned, then met by a fresh
  detector chronon leaving orthogonal records (controlled flip, or controlled flip followed by a turn of
  the record): the joint record law is (1 - xy a.b)/4 whatever the record unitary; the state of B's
  chronon and record is the same whatever A turns or records, or if A does nothing. With
  non-orthogonal records the record law is not the law in x (overlap 1/2: P(record 0 | x = 1) = 1/4).
- **T4** [by hand, trivial] every point of the 4-simplex is the weights of a pair vector on the four
  product lines, so CRY-2041's Cauchy step runs on C^2 (x) C^2 as on the event's four lines.
- **T5** [exact] max CHSH (Horodecki's 2 sqrt(t1^2 + t2^2), valid here because E(a,b) = a^T T b is
  bilinear) is 2 sqrt2 for B's frame off by the identity, a mirror, parity, a Cayley rotation, a
  rotation times a mirror. Put-in (1b), the same frame at both ends, is needed only for the form
  -a.b in the lab's directions, not for CHSH > 2.
- **T6** [exact] cos l|00> + sin l|11>: T = diag(s, -s, 1), m_A = m_B = (0, 0, cos 2l); defect
  T - m_A m_B^T = diag(s, -s, s^2), s = sin 2l: outcome independence for all settings iff s = 0 iff
  max CHSH 2 sqrt(1 + s^2) = 2 (CRY-1655). For pure pair states of the machine: violation iff
  entangled iff outcome independence fails.

## The decision (by hand: logic on the exact results)

Bell's CHSH bound holds for every model P(x,y|a,b) = sum_l rho(l) P(x|a,l) P(y|b,l) with rho
independent of (a, b) (QUA-122 on a net). Take for l the machine's complete state of the pair, its
vector. Then:
- measurement independence: holds exactly (T7; the vector is S whatever came in, given the one i);
- parameter independence (no signalling): holds exactly (T2, T3; CRY-098);
- outcome independence: FAILS (T2), exactly where the vector is not a product (T1, T6), i.e. at P3's
  difference output.
Factorisability = PI and OI (Jarrett 1984; Shimony; from memory). So the machine's amplitude layer is
not a local hidden-variable model; it is in quantum mechanics' own position, which Bell's theorem
allows and indeed requires of anything that reaches 2 sqrt2 with PI and MI. Bell's bound applies to
the counted layer read as local variables (the hidden ripples, CRY-2046: at most 2), and CRY-2058
already has the ripples gating only the rate of readings. The two candidate failures named in the
brief: "outcomes are not functions of local variables" is the one (it is OI's failure, made by the
event of two); "measurement independence through the one start" is NOT used, and the one i makes it
unnecessary (T7).

Under QUA-089 read literally (far places only turn, and here pre-measure unitarily; marks only where
the records meet) the far dynamics is local in the strongest sense (T3: nothing at A changes B's
chronon and record); what Bell's theorem assumes and this reading does not have is a single outcome
written at each far place before the records meet (the relative-state reading; Deutsch and Hayden 2000,
from memory). Both readings give the same numbers; neither needs a joint rule at the meeting.

Is the singlet's law derived? Given the one i: P3's difference output is S (T1, T7); the Hopf reading
is forced given CRY-2064's premise (E) (put-in (1a) gone); Born's rule on the pair's four joint lines is
the same rule as on any four lines (T4, CRY-2041); with local meetings leaving orthogonal records (T3)
the joint law is (1 - xy a.b)/4 in the modem sphere's directions. There is no separate "singlet's law".
What is put in, every item already counted elsewhere: the one i (CRY-857); Born's premises (chance a
function of the state, the same rule on every line, the continuum for (2 +- sqrt2)/8; CRY-2041,
CRY-2030); premise (E) of CRY-2064; the modem sphere's directions taken as E12's by one isometry for all
chronons (1b: only for the form -a.b); a reading is a local meeting leaving orthogonal records
(CRY-2037 (3), CRY-2062 (ii)); the source's pair is the difference output (a heralded branch; P3 makes
both outputs, CRY-2061).

One structural statement the papers must make (a debt in plain sight, not a put-in of a law): the
pair's vector is part of the machine's state and is not a function of the two chronons' counted roots;
by Bell's theorem it cannot be (CRY-2046). So "the machine is E8 with its ticks" must be read with the
chronons' amplitudes, combined over C, as part of the machine.

## Failed predictions

- P5 in part: predicted that neither (1b) nor (2) is needed for CHSH > 2. True for (1b). FALSE for (2):
  without the one i, P3's difference output for generic inputs violates Bell's bound in only 118 of
  200 cases (down to sqrt2); run 2220 H's input (opposite spins on axes) was a special case where it
  reaches 2 sqrt2. The one i is load-bearing for the violation itself, not only for the form -a.b.
- Not predicted: the one i is also what makes measurement independence exact for the pair's vector (T7).

## Slips

- First draft of T3 defined an unused `turn` helper and a non-unitary Dn for the non-orthogonal record
  case; the latter is reported only as an overlap, not a unitary computation.

## Limits

- Pure states, one pair, two settings a side; no loopholes, no detection efficiency, no timing.
- The "no one i" alternative is one model (tensor product over R, each chronon's own i, Hopf
  readings); other ways of combining walkers without one i are not tested.
- Jarrett's split, Gisin's theorem, Deutsch-Hayden: from memory, not opened.
- Where the reading meeting sits in E12 for spacelike-separated records (H-010) is unchanged: under
  reading Q-a it needs nothing beyond quantum mechanics' own account; under QUA-089 literal it is the
  relative-state reading.
- No Lean (none may be run now). Lean statements to draft: d = det S (polynomial identity); PI and
  the OI defect (polynomial identities); the product-vector factorisation; the no-one-i counterexample
  37 sqrt2/31 < 2 (exact rational matrices).
- No hostile read.

## NEW relative to earlier records

- CRY-2037/run 2220: the chain's numbers are not new; new is the classification (which Bell hypothesis
  fails, where), T7 (input-independence of the normalised output, hence MI exact), T8 (the one i is
  needed for CHSH > 2 at generic inputs; run 2220 H tested one special input), T5 (put-in (1b) is not
  needed for CHSH > 2), and the replacement of "the singlet's law put in at the reading" by Born on the
  joint lines.
- CRY-2064: splits CRY-2037's put-in (1) into (1a), now forced given (E), and (1b), remaining.
- CRY-2046/2059: unchanged; they now read as the statement that the counted layer is the only place
  Bell's theorem applies.
- QUA-122: its hypotheses are named here against the machine; MI and PI hold, OI fails.
