# Run 2198: electron shells as counts; Maxwell's fish-eye on the chronon's square gives Madelung's n + l (9 Dec)



Files: `predictions.md` (written before computing), `run.py`, `out.txt` (17 s, 85 MB peak; sympy and Fractions only).

## Searched first
`registry.py find`: Madelung (only lattice Madelung *constants*: CRY-404, CRY-452, CRY-1246), noble gas 0, fish-eye 0,
Demkov 0, periodic table 0, electron shells 0, aufbau 0, stereographic index 0, Lenz (CRY-083, CRY-442, CRY-1997),
n + l (CRY-711, CRY-713, unrelated). `seen.py`: Madelung (same lattice sums), fish eye 0, Maxwell fish 0, noble gas 0,
Demkov 0, Janet 0, "2, 10, 18, 36" 0, periodic table (notes/DECK-PLAN.md, notes/named-gaps-2026-11-28.md: "the
periodic table ... far"), shell closures (HL-44, CRY-1868, CRY-1974: nuclear only). No record has the noble-gas
closures, Madelung's rule, the fish-eye or Demkov-Ostrovsky. Read: runs 2195-2197; CRY-1868, 1883, 1987-1997.

## Tested
(1) the noble-gas and alkaline-earth closures as counts of hydrogen's (n, l) orbitals; three gradings of one lattice;
(2) Maxwell's fish-eye and its generalisation U = -lambda/(r^2 ((r/R)^mu + (R/r)^mu)^2) at E = 0, in Mercator's
coordinate, pulled back by the chronon's KS square; threshold slopes; (3) n + l on the chronon pair of CRY-1996.
Textbook items from memory: the noble-gas list, Madelung's rule, Maxwell's index 2/(1 + r^2), that Demkov and
Ostrovsky (around 1971-72) found n + l degeneracy for a fish-eye-type potential (their exact form NOT used: derived here).

## Results

### (1) The count (computed exactly; the hand formulas checked)
Group the orbitals by k = n + l: l = 0 .. ceil(k/2) - 1, so a group has

$$\sum_{l=0}^{\lceil k/2\rceil-1}(2l+1) = \lceil k/2\rceil^2:\quad 1,1,4,4,9,9,16,16 \quad(\times 2\ \text{spin}).$$

Each group carries exactly the l-content of hydrogen's level n' = ceil(k/2): every hydrogen level twice.
- Whole groups close at A(K) = 2, 4, 12, 20, 38, 56, 88, 120: helium and the ALKALINE EARTHS (Be, Mg, Ca, Sr, Ba, Ra;
  120). A(2m) = 2m(m+1)(2m+1)/3 = 2 x hydrogen's closure 2 sum n^2 (4, 20, 56, 120 = 2 x 2, 10, 28, 60).
- The NOBLE GASES are the groups minus their last s: period p = (the s of group p) + (the l >= 1 orbitals of group
  p + 1), of size 2 ceil((p+1)/2)^2 = 2, 8, 8, 18, 18, 32, 32, and

$$Z_{\rm noble}(P) = A(P+1) - 2:\qquad P = 2m-1:\ \tfrac{2m(m+1)(2m+1)}{3} - 2,\qquad P = 2m:\ \tfrac{2m(m+1)(2m+1)}{3} + 2(m+1)^2 - 2,$$

  giving 2, 10, 18, 36, 54, 86, 118 (the target). The "every square twice except the first" is exactly: every square
  twice in the groups (1s and 2s are the two copies of 1), the noble cut moves each group's s into the next period.
- One lattice (n_r, l), each orbital 2(2l+1) states, three linear gradings g = a n_r + b l:

$$(1,1):\ g = n-1\ \text{(hydrogen, every square once)};\quad (2,1):\ g = N\ \text{(oscillator, alternate squares)};\quad (1,2):\ g = n+l-1\ \text{(Madelung, every square twice)}.$$

  Cumulative: 2, 10, 28, 60, ...; 2, 8, 20, 40, 70, 112, 168, 240; 2, 4, 12, 20, 38, 56, 88, 120. And
  osc(2m - 1) = 2 A(2m) = 4 H(m): 8, 40, 112, 240 = 2 x (4, 20, 56, 120) = 4 x (2, 10, 28, 60) (exact; 240 = 2 x 120).
- The spin-orbit series is NOT a linear grading of (n_r, l) (none with a, b in 1..3): it needs j. Exact rule: the
  stretched states (n_r = 0, j = l + 1/2) sit at G = l, all others at G = 2 n_r + l + 1; shells N(N+1) + 2, cumulative
  n(n^2 + 5)/3 = 2, 6, 14, 28, 50, 82, 126, 184 (CRY-1868); closure = oscillator closure of shell N - 1 plus the top
  stretched j of shell N (2C(N+2,3) + 2(N+1)).
  Shape (pointed out, a reading): both real-world cuts move ONE subshell across a group boundary: the nucleus pulls the
  highest-l stretched orbital DOWN into the shell below; the atom pushes each group's s (lowest l) UP into the next
  period. In both, high l sits below low l at the boundary.

### (2) The fish-eye (computed exactly)
- In Mercator's coordinate t = ln(r/R), with u = r^(1/2) w(t), the zero-energy radial equation for
  U = -lambda/(r^2 ((r/R)^mu + (R/r)^mu)^2) is exactly the Poschl-Teller well

$$w'' + \Big[\frac{\lambda}{4\cosh^2\mu t} - (l+\tfrac12)^2\Big]w = 0,\qquad \mathrm{sech}^2\varphi = 1-u^2 = 4\alpha\omega = \cos^2\theta .$$

  For Maxwell (mu = 1), r n(r) = sech(ln r) = cos theta: the fish-eye's index times r is the modem's cos theta.
  Zero-energy states w = sech^kappa(mu t) C^(kappa+1/2)_(n_r)(tanh mu t), kappa = (l + 1/2)/mu, at
  lambda = 4 mu^2 s(s + 1), s = n_r + kappa (all 16 cases n_r, l <= 3, both mu, solve the ODE exactly; that these are
  all the decaying solutions is Poschl-Teller theory, textbook).
- **Maxwell's own fish-eye (mu = 1) does NOT give Madelung.** lambda = 4N^2 - 1, N = n_r + l + 1: hydrogen's grouping,
  N^2 states. It is Fock's S^3 read in position space: u = Omega^(-3/2) phi_Fock solves Lap u + (n^2 - 1/4) Omega^2 u = 0
  for 1s, 2s, 2p, 3s, 3p, 3d, 4f (same harmonics; conformal weight 1/2 against Fock's 2; u = tanh ln(r/R) = -xi_4).
- **mu = 1/2 gives Madelung exactly:** U = -lambda R/(r (r + R)^2) (Coulomb at small r, 1/r^3 far), s = n_r + 2l + 1
  = n + l, lambda = (n + l)(n + l + 1), groups ceil(k/2)^2. (Demkov-Ostrovsky's potential, I believe; not checked.)
- **mu = 1/2 is the 4D Maxwell fish-eye on the chronon:** with x = q i conj q (run 2196's KS square, r = |q|^2),
  Psi(q) = psi(x(q)) solves Lap_4 Psi + 4 lambda R/(|q|^2 + R)^2 Psi = 0 (n_r <= 2, l <= 3), and Omega^-1 Psi is an S^4
  harmonic of degree K = n_r + 2l = n + l - 1 (eigenvalue -K(K+3), lambda = (K+1)(K+2)). Exact only at E = 0 (an energy
  would become 4|q|^2 E, an oscillator term). The fibre-neutral (Q = m_R = 0) harmonics of degree K have
  l = 0..floor(K/2), (floor(K/2)+1)^2 states: **the doubling of the squares is the chronon's square doubling the
  angular degree (L_4 = 2l).**
- Same sphere? The mu = 1 sphere is Fock's S^3 (in position space). The Madelung sphere is S^4, one dimension up, whose
  fifth coordinate is X5 = tanh(ln|q|) = tanh((1/2) ln(r/R)): the modem's u at varphi = ln|q|, half Mercator's ln r. It
  has the form of run 2197's C3 sphere (quaternionic Hopf of a pair, u = tanh ln|y|) with y = q: same S^4 = HP^1 by
  formula; that the electron's chronon IS the pair's ratio q1 q2^(-1) is a reading.
- Threshold slopes (mu = 1/2, R = 1, hbar^2/2m = 1; exact rationals): dE/dlambda = -<f> is 0 for every s (u -> const at
  infinity, not normalisable: s binds only quadratically) and grows with l in every group k = 2..9, e.g. k = 7:
  6p -1/2128, 5d -1/80, 4f -1/8; k = 9: 8p -1/7239, 7d -7/2109, 6f -14/551, 5g -14/95. So just above each threshold the
  group orders highest l first and s last: Madelung's "then by n". With the s of each group the last, weakly bound
  member, the count bound by more than O(epsilon^2) at lambda = k(k+1) + epsilon is A(k) - 2 = the noble gases.
  Order ACROSS groups away from threshold (deep states) was not computed.

### (3) n + l on the chronon pair (exact counting; the physical identification a reading)
In D^j(chi1) D^j(chi2)^dag, the spin-l part of V_j x V_j has highest weight [a,b]^c a1^l b1^l with c = 2j - l
contractions between chi1's and chi2's indices (checked 2j = 0..6). So n_r = c = the number of contracted pairs, and
Fock's (n,l) harmonic has xi_4 = <chi1,chi2> degree exactly c (n <= 5, harmonic on R^4). With F = 2l free indices:

$$n-1 = \tfrac{F}{2} + c,\qquad N_{\rm osc} = \tfrac{F}{2} + 2c,\qquad n + l - 1 = F + c = K_{S^4}.$$

Madelung's n + l - 1 counts every free chronon index once and every contracted pair once; hydrogen counts free indices
at half weight. The S^4 picture says the same: a free index pair is one degree of the chronon's square (weight 2 per l),
a contracted pair one degree of the linear fifth coordinate.

## Failed predictions
None failed. P8 (threshold slopes grow with l, s last; 50 % confidence) HELD in all groups k = 2..9.
Not predicted: osc(2m-1) = 2 A(2m) = 4 H(m); the threshold s-last reading of the noble-gas cut.

## Slips
- First version of the linear-grading search had a dead loop variable (c0); removed, rerun, same result.
- The brief's form "U = -v/(r^2 (1 + (r/R)^2)^2)" is Maxwell's (mu = 1), which gives hydrogen's n, not n + l.

## Limits
- Madelung's rule, the noble-gas list and the fish-eye literature are from memory; Demkov-Ostrovsky's own potential and
  any hidden symmetry group they or Kitagawara-Barut give were NOT checked. A hidden SO(4) making each Madelung group one
  irreducible (j',j') is suggested by the count (the l-content is hydrogen's level ceil(k/2)) but was not constructed;
  the fibre-neutral sector of one SO(5) multiplet is what was shown.
- The model is a Sturmian (zero-energy, coupling-eigenvalue) problem; lambda and R are free; nothing here says why an
  atom's effective field would be the 4D fish-eye on the chronon (reading). No energies were computed away from
  threshold; no measured energies compared.
- The noble-gas cut (s last) is reached from threshold slopes only (first order in lambda - lambda_k).

## NEW relative to earlier records
- vs CRY-1992 (oscillator = 2 sum of alternate squares) and CRY-1868/1883: the atom's closures as the third grading of
  the same (n_r, l) lattice; alkaline earths = 2 x hydrogen; noble = A(P+1) - 2; osc(2m-1) = 2 A(2m) = 4 H(m); the
  spin-orbit series needs j (explicit rule).
- vs CRY-1990 (KS turns Coulomb into the 4D oscillator) and CRY-1995/1997: at E = 0 the same chronon square turns the
  mu = 1/2 fish-eye into Maxwell's 4D fish-eye on S^4, whose fibre-neutral degrees are n + l; the modem's sech^2 is the
  radial well in Mercator's coordinate.
- vs CRY-1989/1995 (Fock's S^3 on the modem): Maxwell's 3D fish-eye is that S^3 in position space (weight 1/2 vs 2).
- vs CRY-1996: n_r is the number of contracted index pairs between the two chronons; n + l - 1 = free indices + pairs.
