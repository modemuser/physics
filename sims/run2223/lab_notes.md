# Run 2223: does P3 force shares to be sizes squared? (the dictionary $\chi=(\sqrt\alpha e^{ia},\sqrt\omega e^{ib})$)

10 Dec 2026. Asked via the measurement discussion. Exact sympy for the identities and the
polynomial solves; exact arithmetic in $\mathbb Z[\zeta_8,1/2]$ (Fractions over the basis $1,\zeta,\zeta^2,\zeta^3$) for
the reached states. 11 s, 90 MB. Files: predictions.md (written first), run.py, out.txt, draft_record.json. Nothing
outside this folder touched; no commit.

## Searched first
By the caller: 'sizes squared' (BOT-244, WAL-042, CRY-2039), 'plain squares' (BOT-241, BOT-244); nothing on
'dictionary' or 'quadratic shares'. Here: `registry.py find dictionary shares sizes squared` (98 hits; the relevant ones
CRY-2039, BOT-244, BOT-125, BOT-126), `registry.py find Gleason frame function` (CRY-096, CRY-627, CRY-642, CRY-538),
`seen.py quadratic share event`, `seen.py Gleason`. Read: P3 and the line under the presuppositions in PREMISES.md
("the squares are kept and are the only power kept; so a wire's share is its square", by hand), QUA-099, BOT-244,
BOT-241, CRY-777, CRY-1313, CRY-2026 to CRY-2030, CRY-2039, CRY-2040. Most relevant earlier result: **CRY-627** (Lean:
a frame-additive weight on E8's 120 root lines in $\mathbb R^8$ is a quadratic form $e^TMe$, trace 1; positivity of M
not forced). This run is the same mechanism at the size of the pair, with the event as the source of the frames.

## Tested and predicted
See predictions.md (six items). In short: the event's weights are degree 2 (1); only $p=2$ is kept (2); on one chi
nothing beyond $g(x)+g(1-x)=1$ (3); on the pair, four lines with one normalisation, $g$ additive, hence $g=x$ on the
continuum (4); on the reached field the Galois twist survives (5); BOT-244 is decided by the turns and P4, not by sum
and difference alone (6).

## Results
Set-up: $\chi=(z_1,z_2)$, share of a half $g(|z|^2)$ (phase-blind per half, as given), P3's event on two chi
$a,b$: $s=(a+b)/\sqrt2$, $d=(a-b)/\sqrt2$.

**(1) Outcome weights** (computed exactly). Per line and per chi
$$|s|^2=\tfrac12(|a|^2+|b|^2)+\mathrm{Re}\langle a,b\rangle,\qquad |d|^2=\tfrac12(|a|^2+|b|^2)-\mathrm{Re}\langle a,b\rangle,$$
total degree 2 in the real coordinates; $|s|^2+|d|^2=|a|^2+|b|^2$. For quaternion amounts
$|q_a\pm q_b|^2/2=\tfrac12(|q_a|^2+|q_b|^2)\pm\mathrm{Re}(q_a\bar q_b)$: the channels differ by QUA-099's conjugate
cross term; the plain $\mathrm{Re}(q_aq_b)$ does not appear.

**(2) Powers** (exact). $(1,0)\mapsto(1,1)/\sqrt2$: $\sum|{\rm out}|^p=2^{1-p/2}=1$ iff $p=2$. PREMISES.md's line holds.

**(3) One chi** (exact). The event maps $(x,1-x)$ to $(\tfrac12+\sqrt{x(1-x)}\cos\phi,\ \tfrac12-\dots)$, the same
two-line simplex; $g_c(x)=x+c\,x(1-x)(1-2x)$ (degree 6 in chi, in $[0,1]$ for $|c|\le1$) and $x+c\sin2\pi x$ pass
before and after every event. Polynomials of degree $\le 8$ solving $g(x)+g(1-x)=1$: 4 free coefficients
($c_1,c_3,c_5,c_7$). This is Gleason's failure in dimension 2: on one chi P3 forces nothing.

**(4) The pair** (exact checks; the general step by hand). The event's outputs are not separately normalised
($|s|^2=1+\mathrm{Re}\langle a,b\rangle$; e.g. $3/2$, $4/3$): the two outcome chi share one normalisation, so P3's own
setting is four lines with $\sum_{i=1}^4x_i=1$. Every point of the simplex is an event output from two unit chi
(by hand: $s=\sqrt2(\sqrt{x_1},\sqrt{x_2})$, $d=i\sqrt2(\sqrt{x_3},\sqrt{x_4})$ make $\langle s,d\rangle$ imaginary, so
$|a|=|b|=1$; checked exactly at three points). With the same $g$ on every line (P3: "the lines of a place are treated
alike") and the shares of the four half-outcomes adding to one:
$$\textstyle\sum_{i=1}^4 g(x_i)=1\ \text{on the simplex},\quad g(x)+g(1-x)=1\ \Rightarrow\ g(0)=0,\quad g(x)+g(y)=g(x+y),$$
Cauchy's equation; $g$ bounded on an interval (positivity does it), or continuous at one point, gives $g(x)=x$.
Exact: polynomial $g$ of degree $\le 8$ on four lines alone leaves $g=c_1x+(1-c_1)/4$ (every non-linear term killed;
three lines suffice for that); with the one-chi equation or $g(0)=0$, $g=x$ uniquely. The counterexamples die on exact
event outputs: at $(1/2,1/4,1/4,0)$, $\sum g_c-1=3c/16$, $\sum(x+c\sin2\pi x)-1=2c$.

**(5) The reached field** (exact, 38,572 pair states from $e_0$: H on any two of four lines, eighth turn on any line,
depth 6). Born and the twist $\sigma(\sqrt2)=-\sqrt2$ both sum to 1 on every state (0 failures), $\sigma(w)\ge0$ on
every weight (0 failures), 25,468 states carry an irrational weight where they differ (largest gap
$w=33/64+\tfrac5{16}\sqrt2=0.9576$, $\sigma w=0.0737$). $g_c$ ($c=1/2$) fails on 38,257 of 38,572. The twist is additive,
so it is exactly the pathological Cauchy solution: on $\mathbb Z[\sqrt2,1/2]$ the additive $g$ are
$g(a+b\sqrt2)=a+kb$, and nonnegativity on the reached weights gives $k\in[-17/12,17/12]$ at depth 6 (tending to
$[-\sqrt2,\sqrt2]$ as the reached pairs $(w,\sigma w)$ fill $[0,1]^2$, CRY-2030), i.e.
$$g=t\,x+(1-t)\,\sigma(x),\qquad t\in[0,1],$$
CRY-2030's family, now reached from the share side: the pair has removed every non-additive $g$ but not the twist.

**(6) BOT-244** (exact). Sum and difference is a real map: it keeps $\sum|q|^2$ and $\sum\mathrm{Re}(q^2)$ alike
(residual 0 for both). It does not decide alone. The single-wire quarter turn $z\mapsto iz$ sends
$\mathrm{Re}(z^2)\mapsto-\mathrm{Re}(z^2)$ and keeps $|z|^2$; the only real quadratic forms on a line kept by it are
$p(x^2+y^2)$. Plain squares also go below nothing ($-1/4$ at $z=i/2$, against P4) and do not sum to one on a unit chi
($(1/\sqrt2)^2+(i/\sqrt2)^2=0$). Verdict for BOT-244: shares are sizes squared, decided by the tick's single-wire turns
and P4, with P3 supplying the degree (4); plain squares are the quarter turn's image (BOT-241/244's algebra), no
share.

## Verdict
P3 does force degree 2, but only on the pair and only up to the continuum. On one chi it forces nothing (dimension 2).
On two chi (P3's own setting: four lines, one normalisation, every simplex point an event output), "same share rule on
every line" plus "the half-outcomes' shares add to one" gives Cauchy's equation, so every non-additive $g$ (polynomial,
trigonometric, $x+c\sin2\pi x$, the degree-6 $g_c$) is excluded; what survives is the additive family, and on the
states the events reach that is exactly the Galois twist of CRY-2030. So the dictionary does not leave the ledger as a
fresh derivation; it **merges** with CRY-2030/CRY-2039's continuum premise: Born rests on P3 (on the pair), the
same-rule and normalisation readings (Z0, already in the chain), P4 (positivity), the single-wire turns (phase-blind,
sizes not plain squares), and one put-in, the chance is defined on the continuum (equivalently the observer's real
place, CRY-2039/2040). Two ledger lines (CRY-777's Born, the dictionary) become one.

## Lean statement (text, not built)
```
-- the event's outputs cover the four-line simplex
theorem event_outputs_cover (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
  ∃ a b : Fin 2 → ℂ, (∑ k, ‖a k‖^2 = 1) ∧ (∑ k, ‖b k‖^2 = 1) ∧
    ∀ k, ‖(a k + b k)/√2‖^2 / 2 = x k ∧ ‖(a k - b k)/√2‖^2 / 2 = x (k+2)
-- the share on the pair is the size squared
theorem share_is_size_sq (g : ℝ → ℝ) (hpos : ∀ t ∈ Set.Icc 0 1, 0 ≤ g t)
  (hpair : ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∑ i, g (x i) = 1)
  (hchi : ∀ t ∈ Set.Icc (0:ℝ) 1, g t + g (1 - t) = 1) : ∀ t ∈ Set.Icc (0:ℝ) 1, g t = t
-- the twist meets the same hypotheses on Q(√2) (σ additive, σ 1 = 1, σ ≥ 0 on reached weights): the continuum is used
```
(The second is Cauchy with a positivity bound; Mathlib has `AddMonoidHom.toRealLinearMap` for continuous additive
maps; boundedness from `hpos` and `hpair` gives monotonicity on [0,1], which is enough.)

## Failed predictions
None of the six failed. One imprecision in prediction 4: "polynomial $g$ has the unique solution $g=x$" on four lines
alone is false; four lines leave $g=c_1x+(1-c_1)/4$, and the constant needs $g(0)=0$ or the one-chi equation.

## Slips
- First run: complex symbols not declared real, so sympy could not simplify $\mathrm{Re}$; fixed.
- out.txt line printed "g = x, unique" for the four-line solve before the constant was fixed; message corrected and
  the combined solve added.
- A printed note "(not 1 ...)" beside $|s|^2$ was wrong for the third example ($|s|^2=1$ there); reworded "in general".

## Limits
- Phase-blindness per half is taken as given (the discussion's by-hand step), not derived from the discrete turns; with
  only eighth turns a share could still depend on $\arg z$ mod $\pi/4$. On the continuum, Gleason in complex dimension
  $\ge3$ (here 4, the pair) gives $\mathrm{tr}(\rho P)$ without assuming it (cited from memory, as is that Gleason fails
  on rational/algebraic spheres: Kochen-Specker colourings of $\mathbb Q^3$ exist, Godsil and Zaks, from memory).
- "The half-outcomes' shares add to one" and "the same g on every line" are readings of P3 and Z0, not new; that the
  share of a half of an outcome chi is the same function as on a lone chi is a reading.
- The reached set is depth 6 from one start; the $k$ interval is that set's, not the limit.
- No Lean built; the Cauchy step and the cover construction are by hand, checked at points and as polynomial
  identities.

## NEW relative to
- **BOT-244**: decided for shares (sizes squared), and by what: the turns and P4, not sum and difference, which keeps
  plain squares too.
- **CRY-1313**: its open note puts Born in at the amplitude $\sqrt\alpha+i\sqrt\omega$; here the amplitude's being a
  size-squared root is P3-on-the-pair plus the continuum, not a separate put-in.
- **CRY-2039**: there the continuum premise moved into the dictionary; here the dictionary's remaining content is shown
  to BE that premise (every other $g$ is killed by P3 on the pair), so the two coincide.
- **CRY-777**: Born's put-in narrows to the continuum (CRY-2030); the dictionary is not a second line.
- **PREMISES.md** ("the squares are kept and are the only power kept; so a wire's share is its square"): the first two
  hold exactly; the "so" needs the pair (four lines) and the continuum.
- **CRY-627**: same mechanism (frame additivity gives a quadratic form) on E8's lines; here at the pair, with frames
  supplied by P3's event and positivity from the reached field's norms.
