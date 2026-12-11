# Run 2221: does the modem supply Born's continuum premise? The real place of Q(sqrt2, sqrt5)

10 Dec 2026. Asked through the measurement discussion. The claim tested: the modem fixes
which real embedding of the machine's numbers the observer sees, and with it CRY-2030's last premise (the chance on
the continuum, or continuity at one point) stops being a premise about probability. Exact sympy over
Q(sqrt2, sqrt5, i) written as polynomials in a = sqrt2, b = sqrt5, j = i, reduced mod a^2 - 2, b^2 - 5, j^2 + 1;
mpmath (40 digits) only for signatures and to name angles. 1.3 s, 65 MB. Files: predictions.md (written first),
run.py, out.txt, draft_record.json. Nothing outside this folder touched; no commit.

## Searched first
`registry.py find Born`, `find Bell chain`, `find Galois embedding`, `find real place golden conjugate`;
`seen.py Galois conjugate embedding`, `seen.py sqrt5 sign positive definite`. Found:
- CRY-2026..2031, 2034, 2035 (runs 2212-2219): Born from counting on rational weights; Z4 reduced by CRY-2030 to
  "the chance on the continuum (or continuous at one point)", with the Galois twist tau (sqrt2 -> -sqrt2,
  sqrt5 -> -sqrt5) meeting every premise on the reached states; CRY-2035: Z0L without the continuum, so the
  continuum carries only Z4.
- CRY-2037/2038 (run 2220): the Bell chain; the modem's Hopf square |<chi_A, chi>|^2 = (1 + h_A.h)/2,
  h_3 = omega - alpha = u = sin theta (CRY-1317 Bloch table); at the CHSH point theta = pi/4, phi = ln(1 + sqrt2).
- The modem in Lean: CRY-1281, CRY-1312, CRY-1314 (the Hinge: two positive reals adding to one; u = sin theta =
  tanh phi). E8's two golden 600-cells: CRY-855, CRY-1118 (Lean); icosians over Z[phi], CRY-1127 ("the choice of the
  unit root ... choosing a Galois embedding", reported both ways). E12's Salem turn: CRY-1462, CRY-1437; E13's
  eighth-turn pocket CRY-681; E10/E11/E12 Coxeter polynomials HL-45.
- No record treats the choice of real embedding as a premise, or asks whether a form of the machine changes
  signature under a twist.

## Tested and predicted
predictions.md, P1..P7. In short: all algebra twist-equivariant (P1); no definite form goes indefinite (P2); only
order changes (P3); two cosines fix the two signs (P4); the twist of the eighth turn stays inside the machine's group
(P5); E10..E13's Salem fields do not contain sqrt2 or sqrt5 (P6, 70 per cent); outcome (ii) (P7).

## Results

**A. The four places.** $K^+=\mathbb Q(\sqrt2,\sqrt5)$ has four real places $(s_2,s_5)\in\{\pm1\}^2$. Computed:

| place | $\cos\frac\pi4\mapsto$ | $\cos\frac{2\pi}5\mapsto$ | $\frac\varphi2\mapsto$ | $-\frac13$ |
|---|---|---|---|---|
| id | $+\frac{\sqrt2}2$ (45°) | $\frac{\sqrt5-1}4$ (72°) | 36° | 109.47° |
| $s_2$ | $-\frac{\sqrt2}2$ (135°) | 72° | 36° | 109.47° |
| $s_5$ | 45° | $-\frac{\sqrt5+1}4$ (144°) | 108° | 109.47° |
| $s_{25}$ | 135° | 144° | 108° | 109.47° |

Exactly one place gives the observer's real $\cos\frac\pi4$ and $\cos\frac{2\pi}5$; the sign of $\sqrt2$ is read off
the first alone, the sign of $\sqrt5$ off the second alone: two independent bits, no leftover real choice. The
tetrahedral angle is rational and fixes nothing. Left over: the complex orientation $i\mapsto\pm i$ (8 complex
embeddings of $\mathbb Q(i,\sqrt2,\sqrt5)$ = 4 places x 2), invisible to Born ($|z|^2$ is conjugation invariant); it
is the hand.

**B. The hostile point: nothing algebraic fails** (computed, 0 failures). For $U\in\{H, T, S, q\}$ ($q$ the icosian
unit $\frac\varphi2+\frac1{2\varphi}i+\frac12 j$) and each twist $t$:
$$t(U)\,t(U)^\dagger=1,\qquad R(t U)=t\big(R(U)\big),\qquad R R^T=1,\quad\det R=+1,\qquad h(tU\,\chi)=R(tU)\,h(\chi)$$
(the last a polynomial identity in a general chronon $\chi$). The Hopf map stays SO(3)-equivariant with $R$ proper;
nothing goes improper. What moves is the angle: $\operatorname{tr}R(T)=1+\sqrt2\mapsto1-\sqrt2$ (45° to 135°),
$\operatorname{tr}R(q)=\frac{1+\sqrt5}2\mapsto\frac{1-\sqrt5}2$ (72° to 144°). The twisted eighth turn is inside the
machine's own group: $s_2(T)=T^5=TZ$ with $Z=S^2$ the half turn; $s_2(H)=-H=\zeta_8^4H$; the scalar eighth turn
$(1+J)/\sqrt2$ of CRY-681 goes to $-(1+J)/\sqrt2$, the whole turn. So $\langle\text{Clifford},T\rangle$ is mapped
onto itself. No similarity realises the twist ($|\operatorname{tr}T|^2=2+\sqrt2\mapsto2-\sqrt2$). For $\sqrt5$ the
twist is even inner to E8: the clock of five $a_5=W^6$ is a rational matrix, $\sqrt5$ lives only in its
eigenplanes, and Weyl groups are rational groups (every element conjugate to its powers prime to its order; Springer,
cited from memory, not recomputed), so some $w\in W(E8)$ carries the 72° plane to the 144° plane.

Forms: the E8, E9, E10, E12 Cartan forms are rational (fixed pointwise by every twist; signatures (8,0), (8,0,1),
(9,1), (11,1)). The icosian trace-form weights $(6-2\varphi)/5$ and $(4+2\varphi)/5$ are totally positive (0.553 and
1.447 at both places, swapped). The quaternion norm over $\mathbb Q(\varphi)$ has coefficients 1. The Hilbert form is
rational, and reached weights are norms, $\sigma(|z|^2)=|\tau z|^2\ge0$. The Bloch table
$\chi\chi^\dagger=(|\chi|^2+h\cdot\sigma)/2$ is a rational identity. **No positive-definite form goes indefinite**: a
form defined over $\mathbb Q$ keeps its signature at every place, and a pd rational form restricted to a subspace
defined over $K^+$ stays pd at every place. So the Hinge's positivity ($\alpha,\omega>0$) cannot see the twist: the
$\alpha,\omega$ the machine produces are norms, totally positive.

Lorentz: the boost $L=\begin{pmatrix}\sqrt2&1\\1&\sqrt2\end{pmatrix}$ (Mercator at the CHSH point, $\cosh\phi=\sqrt2$)
keeps $\eta$ at all four places, $\det=1$, but at $s_2$ its $L_{00}=-\sqrt2$: **not orthochronous**. CHSH with
$E=-a\cdot b$: at the machine's point $S=2\sqrt2\mapsto-2\sqrt2$, $S^2=8$ at every place, settings stay unit vectors;
$-2\sqrt2$ is a valid CHSH value (one outcome relabelled), Tsirelson holds in $|S|$. At a reached generic point
($a=z,a'=x,b=-z,b'=(\frac{\sqrt2}2,0,-\frac{\sqrt2}2)$) $S=1+\sqrt2=2.414\mapsto1-\sqrt2=-0.414$: **whether a setting
violates Bell's bound is not twist-invariant**; the twisted numbers are those of the twisted settings, a consistent
quantum behaviour.

**C. What changes sign is order, and only order.** Twist-stable (totally positive): Born weights
$(2+\sqrt2)/4$, $(3+\sqrt5)/8$; $\alpha\omega=1/8$; $e^{2\phi}=\omega/\alpha=3+2\sqrt2$; the icosian weights.
Place-dependent: $\cos\theta=\sqrt2/2$ taken as an element, $e^\phi=1+\sqrt2\mapsto1-\sqrt2<0$,
$\cosh\phi=\sqrt2\mapsto-\sqrt2$, $\operatorname{tr}R(T)-1$, $\cos\frac{2\pi}5$, $\operatorname{Re}q$, and the orders
$u_2>u_1$ (tanh) and $\frac38+\frac{\sqrt2}4>\frac12$ (Born, CRY-2030). The machine makes $\alpha,\omega$ as norms;
it makes $\cos\theta$, $e^\phi$, $\cosh\phi$ only as positive square roots after a place is chosen. Under a twist the
Hinge recomputes them from the twisted data and stays consistent ($\theta=\Theta_{ab}-\pi/2$ holds at every place).

**D. The one internal selector, and why it does not reach $K^+$.** E10, E11, E12, E13 have Salem Coxeter turns
($\lambda$ = 1.17628 Lehmer, 1.23039, 1.26123, 1.28064; charpoly = HL-45's formula, checked). The E12 form restricted
to the Coxeter planes is Lorentzian (1,1) exactly on the plane of $\lambda,1/\lambda$ and Euclidean on the six
unit-circle planes (computed in digits). This is a real place picked by signature alone, intrinsic to E12: the
place of $\mathbb Q(\lambda+\lambda^{-1})$ where the turn is a boost. But $x^2-2$, $x^2-5$, $x^2-10$ do not split
over $\mathbb Q(\lambda)$ for any of the four (factor checks; also $d=3,-1,-2,-3,-5$): none of $K^+$'s quadratic
subfields lies in a Salem field, $K^+$ is Galois, so $K^+$ and $\mathbb Q(\lambda)$ are linearly disjoint and the
Lorentzian place leaves both signs free. (E11's discriminant has square class 5, so $\sqrt5$ is in the Galois closure
of its Salem field; the stabiliser of the real root is expected to contain odd permutations, so this does not fix
the sign either: by hand, not computed.) E13's $\Phi_8$ pocket: a Lorentzian plane has no rotation of finite order
but $\pm1$, so both of its eighth-turn planes are Euclidean: no selection (by hand).

## Verdict: outcome (ii), with one qualification
Nothing internal to the modem or to E8..E13's geometry fixes the place: every equation the machine states
(unitarity, SO(3), Hopf equivariance, the forms, the Lorentz form, $S^2=8$) is Galois-equivariant; every positivity
the machine produces is a norm, totally positive; E8 absorbs the $\sqrt5$ twist by an inner symmetry and the Clifford+T
group absorbs the $\sqrt2$ twist as a set; the one intrinsic real place (E12's Lorentzian Salem plane) is disjoint from
$\mathbb Q(\sqrt2,\sqrt5)$. The place is fixed only by asking that the projected angles be the observer's real angles:
$\cos\frac\pi4>0$ and $\cos\frac{2\pi}5>0$, equivalently that the projection be order-preserving, equivalently that
the Mercator boost be orthochronous ($\cosh\phi=+\sqrt2$). That is one adopted statement about the modem, two bits.

The qualification (failed half of the claim): fixing the place does **not** by itself remove the twisted chance.
$p_\tau(\psi)=\iota(\sigma|\psi_k|^2)$ is still a well-defined function of the projected weight $\iota(|\psi_k|^2)$
($\iota$ is injective), and it meets every premise; it is merely discontinuous at the place $\iota$ (and continuous at
the place $\iota\sigma$). What removes it is that the share the modem delivers is the projected weight itself: the
modem's own adopted identity $\omega-\alpha=u=h_3=\sin\theta$ (CRY-2037 B, CRY-1317), with $\theta$ the observer's
real angle at the place $\iota$, or continuity of the share in that angle. So the continuum premise moves into the
modem as one statement, "the modem's share is $\omega=\frac{1+\sin\theta}2$ with $\sin\theta=\iota(h_3)$ at the place
where the machine's turns of order 8 and 5 are 45° and 72°", but that statement already contains Born's formula for a
chronon (the Hopf square), adopted with the modem. The counting derivation (CRY-2026..2035) earns Born on the rational
weights without the modem; on the irrational weights Born now rests on the modem's adopted identity and its place,
instead of on a separate continuity premise about chance. Relocated, not removed; the count of put-ins does not drop,
but the premise is no longer a separate statement about probability: it is the modem (adopted) plus a choice of place
(the observer's angles). [Reworded 10 Dec: the modem's geometry is derived in Lean (CRY-1281, 1312, 1313, 1324); what stays put in is the dictionary chi = (sqrt alpha e^(ia), sqrt omega e^(ib)), shares as sizes squared (CRY-777, BOT-244).]

## Failed predictions
- P1..P6 held. P7 held with the qualification above: I predicted the place would carry the whole premise; it does
  not (the twisted chance is a function of the projected weight too), the modem's share = Hopf-square identity is
  what carries it.
- Not predicted: "violates Bell" is place-dependent at generic reached settings (2.414 to -0.414), though the
  Tsirelson point keeps $|S|$.

## Slips
- First runs stopped on a helper-name clash (M), a sympy eigenvalue call on an integer Cartan matrix and an Integer
  in a format string; fixed, no result affected.

## Limits
- One round. The $\sqrt5$ inner symmetry in W(E8) is cited (rationality of Weyl groups), not recomputed on $a_5$, $b_5$;
  for the pair $(a_5,b_5)$ together (the group 2I) whether $N_{W(E8)}$ induces the Galois outer automorphism is not
  checked. The Salem signatures are in digits; the subfield tests exact. E11's Galois closure argument by hand.
- Only $K=\mathbb Q(i,\sqrt2,\sqrt5)$; CRY-2038's null directions need $\sqrt3$, whose sign is a third bit, fixed the
  same way (cos 30° > 0), not computed here.
- The generic CHSH point is a reached direction set (axes and A3-root directions), not a measured setting.

## Lean statements (text only; no .lean file)
1. Continuity extends Born from Q (Mathlib has it):
```
theorem chance_eq_born {p : ℝ → ℝ} (hp : Continuous p) (hq : ∀ q : ℚ, 0 ≤ (q:ℝ) → (q:ℝ) ≤ 1 → p q = q) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, p x = x
```
via `Rat.denseRange_cast` and `Continuous.ext_on` / `DenseRange.equalizer` (on [0,1], restrict to the subtype or
extend p). The monotone form: a monotone p with p q = q on Q ∩ [0,1] is the identity, by squeezing between rationals
(`exists_rat_btwn`).
2. The standard place:
```
theorem place_unique (f : K →+* ℝ) (h2 : f c8 = Real.cos (π/4)) (h5 : f c10 = Real.cos (π/5)) : f = K.val
```
for `K := IntermediateField.adjoin ℚ {√2, √5}` (a subfield of ℝ), `c8 = √2/2`, `c10 = (1+√5)/4`; with
`Real.cos_pi_div_four`, `Real.cos_pi_div_five` (both in Mathlib), f(√2) = √2 and f(√5) = √5, then
`IntermediateField.adjoin_algHom_ext` (f is a ℚ-algebra hom by `map_ratCast`). An order version:
`(f : K →+*o ℝ)` is unique, as `Real.RingHom.unique` is for ℝ. The count of places is
`NumberField.InfinitePlace` / `nrRealPlaces K = 4` (K totally real, `IsTotallyReal`). Not available: no statement
that a twist keeps the machine's premises (that is CRY-2030's computed content).
3. The twist-invariance facts are one line each: for a ring hom σ fixing ℚ, `σ (det M) = det (M.map σ)`,
`(M.map σ) * (M.map σ)ᵀ = 1` from `M * Mᵀ = 1` (`Matrix.map_mul`, `RingHom.map_matrix_mul`).

## New relative to earlier records
- CRY-2030: its continuum premise is now split in two: the place (two signs, fixed by the angles cos 45°, cos 72°,
  nothing internal fixes it) and the share's continuity in that place's angle; the modem's adopted identity
  omega - alpha = h_3 = sin theta carries the second. CRY-2030's twist is shown to keep every algebraic structure of the
  chain (SO(3) equivariance, proper R, the forms, Lorentz form, S^2 = 8), not only the probability premises.
- CRY-2035: unchanged; its 'continuum only against sigma' is now 'only against the place and the modem's identity'.
- CRY-2037/2038: the Bell chain is place-equivariant; the Tsirelson point keeps |S| = 2 sqrt2; violation at generic
  reached settings is place-dependent; the Mercator boost is orthochronous only at s2 = +1.
- CRY-855/1118/1127: the two 600-cells are the two places of Q(sqrt5), and the twist is inner in W(E8) (cited).
- CRY-1462/HL-45: E10..E13's Salem fields contain none of sqrt2, sqrt5, sqrt10 (new, exact); E12's Lorentzian plane is
  an intrinsic real place, disjoint from K+.
