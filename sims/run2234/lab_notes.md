# Run 2234: is a share's blindness to the phase derived? (Born's put-in (iv))

## Searched first

- `registry.py find phase envariance` (531 records hold half of the words; the relevant ones are the Born chain)
  and `find phase turn far`; the cited records read in full: CRY-2026 (envariance chain, the phase step there
  is "by Z2 alone", on the continuum), CRY-2028 (Z3 by counting; put-in (1): one meeting, one mark, one finest
  label), CRY-2029 (Z0L = Z2 on pure states), CRY-2030 (Galois twist; Z4 to the continuum), CRY-2031 (the swap
  from half turns; normaliser of the tick, order 480), CRY-2034 (run 2218: far turns alone leave 4,329 split
  groups; its own example is psi = ((1 - i sqrt2)/2)|00> + (1/2)|11> against its conjugate, joined only by
  V = diag((-1 + 2 i sqrt2)/3, 1)), CRY-2035 (run 2219: a meeting with an ancilla and a reading, repeated until
  success, realises those joiners; Z0L from Z0 + QUA-089 + counting + state update), CRY-2036 (one-line phases
  u = z / conj z need split primes), CRY-2039, CRY-2040 (turns of order 8, 20, 24), CRY-2041 (the Cauchy step;
  its open note: "Taken as given: a share is phase-blind per half (not derived from the discrete eighth
  turns)"), CRY-1990, QUA-089, QUA-096.
- Found before predicting: the phase pair of CRY-2034's example IS a one-branch phase of angle arccos(-1/3),
  and CRY-2035 already joins it. So the material for (iv) is on the map; what is not on the map is the
  statement that (iv) is a special case of it, and the group of one-branch phases each family of turns reaches.

## Tested

1. The group of one-branch phases diag(u, 1) (other branch fixed) reachable on the far chronon by:
   (a) the tick's normaliser N(<W>), order 480; (b) the half turns (m, Q8 inside W(E8)); (c) the turns of order
   8, 20, 24 as chronon gates (T; an icosian turn; a 15-degree turn), each family alone and all together;
   (d) the meeting with an ancilla and a reading of CRY-2035 (part of premise (ii)).
2. Envariance of phase, exactly: for every reachable u, a phase on the system's branch k equals the far turn on
   the partner's branch k, and the reading's chance cannot depend on it.
3. Which outcome (a), (b), (c).

## Predictions (written before computing)

The coordinator's: 60% dense (b); 25% finite (c); 15% (a).

Mine, after reading CRY-2034/2035/2036:
- 95%: every family of TURNS alone gives a finite group of one-branch phases: the normaliser and anything inside
  W(E8) because W(E8) is finite; Clifford+T because a modulus-one element of Z[zeta8, 1/2] is a root of unity
  (only zeta8^j). So the coordinator's 60% route (dense from the turns of order 8, 20, 24) fails for each
  family alone.
- 50%: the turns of order 24 (sqrt3) and 20 (sqrt5) TOGETHER with the eighth turn give an irrational one-branch
  phase with only 2 in the denominator, because 2 splits into a conjugate pair in Q(zeta24, sqrt5) (it contains
  Q(sqrt -15), where 2 splits), e.g. u = (-7 + sqrt(-15))/8. Whether the generated group reaches it is a search;
  not finding it at small depth would not show absence.
- 90%: with the meeting and reading of (ii) (CRY-2035) every u in U_1(Q(zeta8)) = {u in Q(zeta8): |u| = 1} is a
  far one-line phase, a dense subgroup of U(1) (it contains arccos(-1/3)).
- 85%: outcome (b), sharpened: on every pair of reached states (entries in Q(zeta8)) phase-blindness follows
  exactly from (ii) with no continuum (outcome (a) on the counted stage); for states off the reach the continuum
  (iii) is used, which the Cauchy step of CRY-2041 already uses. So (iv) is not a separate put-in.
- Risk: the four-line pair of CRY-2041 is one system with no partner; the envariance step needs the reading to
  write the line's label into the meeting's partner (pre-measurement). If that is not already counted in (ii)
  (CRY-2028's "one meeting, one mark, one finest label"), it is a new put-in and the outcome is weaker.

## Results (run.py, out.txt; 15 s, peak 232 MB)

### Test 1: the one-branch phases each family of turns reaches

A one-branch phase is $D_u = \mathrm{diag}(u, 1)$ on the far chronon's $\psi = (z_1, \bar z_2)$ (CRY-1990's complex
structure, $R_i$ the scalar $i$; turns are C-linear iff they commute with $R_i$).

- **Arithmetic (by hand; the cyclotomic test computed).** If $u \in \mathcal O_L[1/S]$, $u\bar u = 1$, $L$ CM, and
  every prime in $S$ is fixed by conjugation, then $v_P(u) = -v_P(u) = 0$, $u$ is a unit of absolute value 1 at
  every place, so a root of unity (Kronecker). For $\mathbb Q(\zeta_n)$ the primes above 2 are stable iff
  $-1 \in \langle 2\rangle \bmod n'$: true for $n = 8, 20, 24, 40$; false for $n = 60, 120$ (computed: $\Phi_n$ mod 2).
- **The tick's normaliser** (480, rebuilt): eigenvalue orders $\{1,2,3,4,5,6,10\}$ (exact char polys), so every
  phase lies in $\mu_{60}$; only 8 (half, element) cases keep a quaternion half and act C-linearly, all $\pm 1$:
  **no one-branch phase** beyond $\pm1$ (exact).
- **The half turns** (Q8, the left Hurwitz units in $W(E_8)$, exact): diagonal ones $\pm 1$, $\pm\mathrm{diag}(i,-i)$;
  one-branch group $\{\pm1\}$ ($\mu_4$ with the scalar $i$).
- **Any group inside $W(E_8)$ is finite**, so its phases are roots of unity (by hand). This covers the normaliser,
  the half turns, and the $W(E_8)$ elements of order 8, 20, 24 of CRY-2040.
- **Chronon gates (digits, BFS 120,000 elements each; exact re-check of each irrational find):**

| generators | field | diagonal relative phases found |
|---|---|---|
| $H, T$ (Clifford+T) | $\mathbb Q(\zeta_8)$, 2 stable | $\mu_8$ only (theorem: exactly $\mu_8$) |
| $H, T, m, R_{24}$ (15° about a coordinate axis) | $\mathbb Q(\zeta_{24})$, 2 stable | $\mu_{24}$ only (theorem: finite) |
| $H, T, m, Q_{20}$ (icosian, $w = L_{q^2}R_i$) | $\subset\mathbb Q(\zeta_{40})$, 2 stable | $\mu_8$ only (theorem: finite) |
| $H, m, R_{24}, Q_{20}$; all five | $\subset \mathbb Q(\zeta_{120})$, 2 splits | roots of unity only, depth 8 to 10 (not absence) |
| $H, T, m, R_{24h}$ (15° about the body diagonal $(i+j+k)/\sqrt3$) | denominator $\sqrt3$ | **$\mathrm{diag}$ ratio $(-1 - 2\sqrt2\, i)/3$**, min. poly $3x^2 + 2x + 3$: the tetrahedral angle, not a root of unity (exact; word $H\,T\,H\,R_{24h}^2\,m\,T\,H$) |
| $H, m, R_{24h}, Q_{20}$ | $\sqrt3$, $\sqrt5$ | **$-(\sqrt5 - i)^2/6 = (-2 + \sqrt5\, i)/3$**, min. poly $3x^2 + 4x + 3$ (exact; word $Q_{20}^2 R_{24h}^2 Q_{20}^2 H$) |
| $H, m, R_{24h}$ (no eighth turn) | | $\mu_4$ only, depth 17 |

So: **turns whose denominators are powers of 2 at conjugation-stable primes give a finite group of one-branch phases**
($\mu_8$ for the machine's Clifford+T; $\pm1$ for the normaliser and half turns). A dense group appears as soon as a
turn has a denominator at a prime that splits into a conjugate pair: $\sqrt3$ in the 30° turn about the chronon's
body diagonal (with the eighth turn, or with the icosian), or the prime 3 brought in by a meeting (below).

- **The meeting with an ancilla and a reading (CRY-2035's construction; exact):** for $u = z/\bar z$,
  $W = \begin{pmatrix} M & -\bar n\, 1 \\ n\, 1 & M^\dagger\end{pmatrix}$, $M = \frac{c}{\sqrt2^{\,k}} D_u$, $c = z\bar z$,
  $n\bar n = 1 - c^2/2^k$, $N_{K/K^+}(a + b\zeta + c\zeta^2 + d\zeta^3) = (a^2+b^2+c^2+d^2) + \sqrt2(ab + bc + cd - ad)$:

| $z$ | $u$ | $\cos$ | $k$ | $n'$ ($n = n'/\sqrt2^k$) | chance a meeting |
|---|---|---|---|---|---|
| $1 + i\sqrt2$ | $(-1 + 2\sqrt2 i)/3$ | $-1/3$ | 6 | $(1,-6,-3,3)$, norm 55 | 9/64 |
| $2 + i$ | $(3 + 4i)/5$ | $3/5$ | 6 | norm 39 | 25/64 |
| $3 + i\sqrt2$ | $(7 + 6\sqrt2 i)/11$ | $7/11$ | 8 | norm 135 | 121/256 |
| $1 + 4i$ | $(-15 + 8i)/17$ | $-15/17$ | 10 | norm 735 | 289/1024 |
| $1 + 2\zeta_8$ ($c = 5 + 2\sqrt2$) | | $(-3 + 8\sqrt2)/17$ | 8 | norm $223 - 20\sqrt2$ | 0.239 |

  $W$ unitary exactly in every case, on a two-line and on a four-line far side (CRY-2041's pair). Every
  $u \in U_1(\mathbb Q(\zeta_8))$ is $z/\bar z$ with $z = 1 + u$ (Hilbert 90, by hand). The group is dense in
  $U(1)$: $\cos\theta = -1/3$ is not $0, \pm\frac12, \pm1$, so $\theta/\pi$ is irrational (Niven).

### Test 2: envariance of the phase (exact)

$(D \otimes 1)\Psi = (1 \otimes D)\Psi$ for every diagonal $D$ on $\Psi = \sum_k z_k |k\rangle|k\rangle$, two lines and four
(symbolic). CRY-2034's pair $\psi = \frac{1 - i\sqrt2}{2}|00\rangle + \frac12|11\rangle$, $\psi' = \frac{1 + i\sqrt2}{2}|00\rangle + \frac12|11\rangle$
(both reached, same moduli, phase $u_3$ on branch 0): the meeting gives $E = 0$ with chance $9/64$ for every state of
the pair (difference $0$ symbolically), success branch $= \psi'$ exactly, failure branch $\propto \psi$, $\rho_A$ unchanged.
With CRY-2035's step,
$$p_A(\psi) = (1 - p)\,p_A(\psi) + p\,p_A(\psi'),\quad p = \tfrac{9}{64} > 0 \;\Rightarrow\; p_A(\psi') = p_A(\psi).$$
By turns alone they are not joined: the far joiner is unique ($\rho_A = \mathrm{diag}(3/4, 1/4)$ nondegenerate) and is
$D_{u_3} \notin$ Clifford+T; turns on both sides need $g_A$ diagonal, ratio in $\mu_8$ (by hand).

General step (by hand): two reached Schmidt states with equal moduli differ by $D = \mathrm{diag}(u_k)$,
$u_k = z'_k/z_k \in U_1(\mathbb Q(\zeta_8))$; $D$ is a product of one-line phases; each is one meeting with $p > 0$; so
the chance cannot depend on the phases, exactly, with no continuum. Off the reached field (amplitudes not in
$\mathbb Q(\zeta_8)$), continuity extends it, because the reached phases are dense; on the continuum even the far
Clifford+T turns alone suffice (dense in $SU(2)$, with Z0L/Z2).

### Test 3: the outcome

**(b), sharpened**: on every pair of states the machine reaches, (iv) follows exactly from (ii) (the meeting rule of
CRY-2035) with nothing new, outcome (a) on the counted stage; on the continuum it follows from (iii), already counted,
and the Cauchy step of CRY-2041 needs (iii) anyway. (iv) is not a separate put-in. No Galois-type counterexample
exists for it: the twist of CRY-2030 is itself phase-blind ($|\tau z|^2 = \tau|z|^2$).

### Predictions against results
- Coordinator's 60% (dense from the turns of order 8, 20, 24, outcome (b)): outcome right, mechanism wrong: those
  turns alone (in $W(E_8)$ or as chronon gates with 2-power denominators) give finite groups. Dense comes from the
  meeting with a reading, or from a 30° turn about the body diagonal (a $\sqrt3$ denominator).
- Mine: 95% finite per family: held. 50% irrational from $\sqrt3$ and $\sqrt5$ with only 2 in the denominator: not
  found at depth 8 to 10 (not absence); found instead with a $\sqrt3$ denominator (body-diagonal axis), not predicted.
  90% U_1(Q(zeta8)) by meetings: held on every case built. 85% outcome (b): held.

### Slips
- First pass: sympy left the norm form with $(-1)^{1/4}$, so the $\sqrt2$ part read 0 and the irrational-$c$ case
  failed; fixed with the closed form (checked exactly). The first pass's BFS peaked at 304 MB (limit 300); cap
  reduced to 120,000, peak 232 MB.

### Limits
- Which tower object is "the" order-24 turn on a chronon is a reading; the coordinate-axis and body-diagonal choices
  give opposite answers (finite / dense). The body-diagonal 30° turn is not an element of $W(E_8)$.
- Norm-equation solvability for every $u$ is computed in each case built (and in CRY-2035's 52 primes), not proven
  for all; the obstruction is only inert primes above $p \equiv 7 \bmod 8$ to odd power (CRY-2036), avoidable by $k$
  or a unit factor in every case met.
- The step needs the reading's label written in the meeting's partner as orthogonal states (Zurek's
  pre-measurement): taken as part of (ii) (QUA-096, CRY-2028's one meeting, one mark, one finest label). For a
  lone four-line state with no partner the step does not apply.
- BFS searches are in digits, finds re-checked exactly; "not found" is to the stated depth only. No Lean. No hostile read.

### Exact / computed / by hand
Exact (sympy): normaliser eigenvalue orders and its C-linear action; Q8's diagonals; the irrational words of C;
every $W$ unitary, branch identities and the state-independence of the meeting's chance; the envariance identity.
Digits: the BFS enumerations. By hand: the Kronecker/valuation lemma, finiteness inside $W(E_8)$, Hilbert 90,
uniqueness of the far joiner, the chain to (b).

## New relative to
CRY-2026 (its phase step "by Z2 alone" now says which far turns do it), CRY-2034/2035 (the same joiners, read as
the phase premise; one-line phases for general $u$ and on a four-line far side), CRY-2036 (one-line phases built,
not only needed), CRY-2040 (its order-8/20/24 turns give finite phase groups; the body-diagonal turn is new),
CRY-2041 (its "taken as given: a share is phase-blind per half" is supplied).

## Draft sentence for the papers
Core, Born paragraph, in place of "and that a share ignores the phase in each half": "A phase on one line of the
system is the same phase on the partner's matching line; between any two states the machine reaches, every such
phase is made at the far place by one meeting with a fresh chronon and a reading that writes nothing of the pair, so
a chance cannot depend on it \mk{C CRY-new}. These phases are dense in the circle, the first being the tetrahedral
angle $\arccos(-1/3)$; the turns alone make only the eighth turns. So a share's blindness to the phase is not put
in: it follows from the rules of a reading, and on the continuum from the continuum." The put-in lists (core
lines near 475, 487 and the itemised list near 496; the note's matching list) lose their last item.
