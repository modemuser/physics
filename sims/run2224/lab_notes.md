# Run 2224: measuring with the event's weight: the 4π period, the Hong-Ou-Mandel dip, fermion antibunching

10 Dec 2026. Asked ("Can we use this to measure things now?"), passed on by the coordinator. Diamonds
H-129, H-130, H-131, listed before this run (notes/HOLLOW-DIAMONDS.md, registry/diamonds.json).

## Searched first
- By the caller: CRY-169, CRY-161, CRY-737, CRY-746, H-093 (single-particle interference, done); CRY-772, CRY-785,
  CRY-766 (exchange sign); CRY-820, CRY-622, H-017 (light); CRY-2041 / run 2223 (the event's weights are chances).
- Here: `registry.py find Hong Ou Mandel bunching` (nothing on two-particle interference on an event; hits CRY-153,
  CRY-448..450 parked target specs, CRY-635); `seen.py bunching antibunching` (only the H-131 line);
  `registry.py find 4pi spinor period neutron` (nothing on the 4π interferometer; CRY-372/383 Bott periodicity, not
  this); `seen.py beam splitter` (CRY-737's interferometer, Lean, no splitter modelled); `registry.py find exchange
  sign boson fermion two identical` (CRY-772, CRY-785, CRY-766, CRY-1186, CRY-617, CRY-622);
  `seen.py composite boson photon pair` (nothing on composite-boson statistics of light).
- Read in full: CRY-772, CRY-785 (and the header of Physics/SpaceTime/PauliWithOneHand.lean), CRY-820, CRY-766,
  CRY-2041, run 2223 lab notes, run 2221/2222 lab notes (the machine's angles), diamonds H-017, H-129..H-131, and the
  memory notes on light (a lonely chronon in flight; a pair far apart, meeting only where sent and taken in).
- No earlier record treats two particles on one event of two. New here: everything two-particle.

## What is tested, and why
Run 2223 made P3's channel weights $w_\pm=\tfrac12(|a|^2+|b|^2)\pm\mathrm{Re}\langle a,b\rangle$ into chances. Here they
are used as a measuring device on three published results:
1. H-129: one chronon split by one event, turned by $\theta$ on one line, recombined by a second event.
2. H-130: two light quanta, one in each input of one event.
3. H-131: two electrons (two walkers), one in each input.
Two-particle states live in $(\text{line}\otimes\text{internal})^{\otimes2}$; the event acts as $U\otimes U$ with
$U=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ on the line.

## Predictions (written before any computation)
Coordinator's (from the brief):
- P1 (H-129) filled exactly: $w_\pm=(1\pm\cos\tfrac\theta2)/2$ from the weight formula and $L_a$'s half angle; 4π is
  the quaternion's $-1$ at a full turn. Confident.
- P2 (H-131) with CRY-785 (same second factor ⇒ singlet), two electrons give $P_c=(1+|\langle1|2\rangle|^2)/2$; likely
  in part (the sign rests on CRY-785's reading).
- P3 (H-130) the risk: spin one (CRY-820) ⇒ bunching, dip exact; a pair of chronons as a composite of two fermions ⇒
  visibility $1-P$ ($P$ the purity of one chronon's reduced state, Law 2005, memory); a lonely chronon: say plainly
  if it antibunches.
Mine (added before computing):
- P4: $\mathrm{Re}\langle a,L_qa\rangle=\mathrm{Re}(q)\,|a|^2$ for every chronon $a$, so the 4π fringe is the same for
  every spin state (unpolarised beams show it with full visibility), and the Hopf vector turns by $\theta$ when the
  chronon turns by $q=\cos\frac\theta2+\hat n\sin\frac\theta2$.
- P5: the machine's angles: the weights $\cos^2(\theta/4)$ at $\theta=2\pi k/n$ need $\cos(\pi k/n)$, the cosine of an
  angle of order $2n$. So for $n=8,20,24$ (odd $k$) the weights leave $\mathbb Q(\sqrt2,\sqrt3,\sqrt5)$ (they need
  $\cos22.5^\circ,\cos9^\circ,\cos7.5^\circ$). 80 per cent. The spinor doubles the order: that is the 4π in field form.
- P6: CRY-772's rule ("one sign under the three exchanges $E_a$") pins only the spin part of a pair. Carried to two
  lines it does not fix the sign of the line part; for two walkers it forces the spins into the singlet, where
  fermions BUNCH (standard: spin-singlet electrons bunch). The measured experiments (same spin, product states) lie
  outside the rule's states. So H-131 needs the sign carried to the whole state (Pauli's sign for all states): a
  put-in. 70 per cent.
- P7: a lonely chronon (spin 1/2, CRY-785's sign $-1$ with the same second factor) antibunches: $P_c\to1$, a peak
  where the measurement has a dip: broken in that reading. With opposite second factors the photons are
  distinguishable: no dip. 75 per cent.
- P8: a composite of two fermion chronons moved whole by the event (the event acting on the pair's line): the dip's
  visibility falls below one by an amount of order $P$. 60 per cent on the form $1-P$ exactly.

## Run
`run.py` (44 s, 196 MB; exact sympy for Parts 1, 2, 5; numpy/scipy floats, "digits", for the Fock-space Parts 3 and 4),
`out.txt`. Nothing outside this folder touched; no commit.

## Results

### 1. H-129, the 4π period (exact)
Set-up: one chronon $a$ (four numbers, real or complex) in line 1; event; turn $q$ on line 2; event. With the tower's
own $L_x,L_y,L_z$ (ThirdsOnLinks.lean; checked to be left multiplication by $i,j,k$) and
$q(\theta)=\cos\tfrac\theta2+\sin\tfrac\theta2\,\hat n\cdot L$:
$$\mathrm{Re}\langle a,q\,a\rangle=\cos\tfrac\theta2\,|a|^2\quad\text{for every }a\text{ and every axis }\hat n,$$
(since $\hat n\cdot L$ is real antisymmetric, $\langle a,\hat n\cdot L\,a\rangle$ is imaginary), so the exits weigh
$$w_\pm=\tfrac12|a|^2\big(1\pm\cos\tfrac\theta2\big).$$
$\theta=\pi$: $q=L_a$ (the half turn, $R'_a=-L_a$), $w_\pm=\tfrac12$; $\theta=2\pi$: $q=-1$, $w_+=0$, the exits are
swapped; $\theta=4\pi$: $q=+1$, restored. The observed angle is $\theta$: the Hopf vector $h(a)=a\,i\,\bar a$ obeys
$h(qa)=R_{\hat n}(\theta)\,h(a)$ exactly for every $a$ (checked for $\hat n=z$). So the spin direction turns once while the
weight turns at half speed: the 4π is $L_a^2=-1$, $L_a^4=1$. New (P4 held): the fringe does not depend on the spin
state, so an unpolarised beam shows it at full visibility (Rauch et al. used unpolarised neutrons, from memory).

**The machine's angles** (exact; $w_+=\tfrac12(1+\cos\frac{\pi k}n)$ at $\theta=2\pi k/n$, $k=1..2n$; $\sqrt5$ written
with $\varphi$):

| $n$ | in $\mathbb Q(\sqrt2,\sqrt3,\sqrt5)$ |
|---|---|
| 2 | $\theta=180^\circ{:}\ \tfrac12$; $360^\circ{:}\ 0$; $720^\circ{:}\ 1$ |
| 3 | $120^\circ{:}\ \tfrac34$; $240^\circ{:}\ \tfrac14$; $360^\circ{:}\ 0$ |
| 5 | $72^\circ{:}\ \tfrac12+\tfrac\varphi4$; $144^\circ{:}\ \tfrac14+\tfrac\varphi4$; $216^\circ{:}\ \tfrac34-\tfrac\varphi4$; $288^\circ{:}\ \tfrac12-\tfrac\varphi4$; $360^\circ{:}\ 0$ |
| 8 | $90^\circ{:}\ \tfrac12+\tfrac{\sqrt2}4$; $270^\circ{:}\ \tfrac12-\tfrac{\sqrt2}4$; **$45^\circ$ and every odd $k$: outside** ($\cos22.5^\circ$, degree 4) |
| 20 | only $k\equiv0\pmod 4$ (the five's angles, $\varphi$) and $k\equiv0\pmod5$ ($\sqrt2$); **$18^\circ,36^\circ$, ...: outside** ($\cos9^\circ$, $\cos18^\circ$) |
| 24 | even $k$: $30^\circ{:}\ \tfrac12+\tfrac{\sqrt2+\sqrt6}8$, $60^\circ{:}\ \tfrac12+\tfrac{\sqrt3}4$, $150^\circ{:}\ \tfrac12+\tfrac{\sqrt6-\sqrt2}8$, ...; **$15^\circ$ and every odd $k$: outside** ($\cos7.5^\circ$, degree 8) |

Rule (exact): the weight at a turn of order $m$ needs the cosine of a turn of order $2m$; it lies in
$\mathbb Q(\sqrt2,\sqrt3,\sqrt5)$ iff $m\in\{1,2,3,4,5,6,12\}$. The machine's own turns of orders 8, 20 and 24 give
spinor weights outside the field (P5 held). In the other reading, where the machine's element acts on the chronon
directly as a unit quaternion of order $n$ (run 2221's icosian $q$), $w_+=\cos^2(\pi k/n)$, in the field for
$n=2,3,5,8,10,12,24$ and not for $n=20$ ($\cos18^\circ$); the icosians have orders up to 10 only.

### 2. Two particles on one event (exact)
Lines $\otimes\,\mathbb C^d$ ($d=2$ and $d=4$, the walker's four numbers), input one particle per line, internal
states $u,v$ with $|\langle u|v\rangle|^2=c^2$, the event as $U\otimes U$:

| | $P(2,0)$ | $P(0,2)$ | $P(1,1)$ |
|---|---|---|---|
| bosons (swap $+1$) | $\tfrac{1+c^2}4$ | $\tfrac{1+c^2}4$ | $\tfrac{1-c^2}2$ |
| fermions (swap $-1$) | $\tfrac{1-c^2}4$ | $\tfrac{1-c^2}4$ | $\tfrac{1+c^2}2$ |
| distinguishable | $\tfrac14$ | $\tfrac14$ | $\tfrac12$ |

So $P_c=\tfrac12(1\mp|\langle1|2\rangle|^2)$ and $V=\pm1$, with each single place checked.

**2b. What CRY-772's rule gives with a line label** (exact, 64-dim). With $X_a=\mathrm{SWAP}\,(L_a\otimes L_a)$ acting on
line $\otimes$ four numbers ($X_xX_yX_z=\mathrm{SWAP}$ still holds), the states of the one-per-line sector with one sign
$s$ under all three have dimension 4 for $s=+1$ and 4 for $s=-1$, and **every one has its spins in the singlet**.
With the same second factor ($(R_z\otimes R_z)\psi=-\psi$): $s=-1$ gives $P_c=0$ (bunching) and $s=+1$ gives $P_c=1$.
So fermions (by CRY-785's sign) in the spin singlet bunch, which is standard physics (singlet electron pairs bunch;
Burkard, Loss, Sukhorukov 2000, from memory). The measured kind of input (both electrons the same spin and the same
second factor, a product, total swap $-1$) is NOT a state of the rule: $|(E_x\mp1)\psi|=|(E_y\mp1)\psi|=\sqrt2$. With
Pauli's sign carried to every state, its $P_c=1$. P6 held.

**2c. Spin one** (exact): half turns $h_a$ with $h_a^2=+1$. Internal only: $s=+1$ dimension 3, $s=-1$ dimension 0
(the $(-1)^{2j}$ of CRY-772). With a line label: 9 and 3, i.e. the rule pins the polarisation part and leaves the sign
of the line part free. Here too the boson sign has to be carried to the whole state.

### 3. H-130, the dip, by reading of light

**A. Light is the spin-one band of one walker (CRY-820), its sign $(-1)^{2j}=+1$ carried to the whole state.**
Bosons: $P_c=\tfrac12(1-|\langle1|2\rangle|^2)$, $P(2,0)=P(0,2)=\tfrac14(1+|\langle1|2\rangle|^2)$, $V=1$ exactly.
The dip is reached, resting on CRY-820's reading of light and on the carried sign.

**B. Light is two fermion chronons bound at one place** (species $a,b$, $A_l^\dagger=\sum_k\sqrt{\lambda_k}\,a^\dagger_{lk}b^\dagger_{lk}$,
purity $P=\sum\lambda_k^2$). How the event acts on a bound pair has to be chosen:
- per chronon ($U\otimes U$ on $a$ and $b$): one photon comes out split with chance $\tfrac12$ exactly, so a bound
  pair cannot go through that way;
- substitution $A_0^\dagger\to(A_0^\dagger+A_1^\dagger)/\sqrt2$: the output is $(A_0^{\dagger2}-A_1^{\dagger2})|0\rangle/2$,
  $P_c=0$ exactly (fermion bilinears on different lines commute), but its norm squared is $1-P$: not a unitary event;
- unitary pair hopping $e^{\theta K}$, $K=A_1^\dagger A_0-A_0^\dagger A_1$, $\theta=\pi/4$ (one photon alone: exactly
  $\tfrac12:\tfrac12$; two distinguishable photons: $\tfrac14,\tfrac14,\tfrac12$ checked). For equal Schmidt numbers
  ($P=1/d$) the dynamics stays on three states and (exact)
  $$P_c=\cos^2\!\Big(\frac\pi2\sqrt{1-P}\Big),\qquad V=-\cos\big(\pi\sqrt{1-P}\big)=1-\frac{\pi^2P^2}8-\frac{\pi^2P^3}{16}+O(P^4),$$
  matching the Fock-space numbers to 6 digits ($d=2..5$: $V=0.606,0.838,0.913,0.946$; $d=10$: $0.987$). Unequal
  spectra stay near it ($\lambda=(0.4,0.3,0.2,0.1)$: $V=0.859$ against $0.872$ at the same $P$). An unentangled
  pair ($P=1$) antibunches fully, $V=-1$. To reach $V\ge0.9,\,0.99,\,0.999$ the pair needs $P\le0.267,\,0.088,\,0.028$,
  i.e. entanglement over at least 3.8, 11.4, 35.4 modes. The records do not fix $P$, so this reading is not decided.

**C. Light in flight is a lonely chronon (our settled picture), a walker's four numbers, spin ½.** With CRY-785's
sign (same second factor, $-1$) carried: $P_c=\tfrac12(1+|\langle1|2\rangle|^2)\to1$, a peak where every HOM
experiment has a dip, $V=-1$. **Broken.** Adding each chronon's partner at its source (the pair far apart, Part 4,
digits): $P_c=\tfrac12(1+\mathrm{tr}\,\rho_1\rho_2)$ (6 cases, agree to $10^{-6}$): the partners at two different
places factor out and the travelling chronons still antibunch. **Broken.** With opposite second factors the two are
distinguishable: $P_c=\tfrac12$, no dip. **Broken.** (P7 held.)

So the measured dip decides between the readings: what crosses the event cannot be a spin-½ chronon carrying
Pauli's sign. It has to carry the spin-one band (A), or be a pair of chronons entangled over at least about eleven
modes (B), or the lonely chronon's exchange sign must be $+1$, which CRY-785 gives only with opposite (singlet) second
factors, and that makes two independent photons distinguishable. One line of thought, not tested: the working rules's "one
chronon's square is light-like": a bilinear in one chronon is even, its sign $(-1)^2=+1$; if what the event sees is the
square, the dip holds, but that is reading A's sign said again, not derived.

### 4. H-131 (exact given the sign)
Two walkers with the same second factor and total swap $-1$: $P_c=\tfrac12(1+|\langle1|2\rangle|^2)$,
$P(2,0)=P(0,2)=\tfrac14(1-|\langle1|2\rangle|^2)$, $P_c=1$ at full overlap. But CRY-785's sign is proven only for states
with one sign under the three exchanges, all of which are spin singlets (2b), and those bunch. The measured
same-spin electrons are outside that set. The antibunching needs Pauli's sign carried to every state of two walkers:
one put-in, the same one that A needs for light ("the internal exchange sign is the particle's statistics").

### Single-particle remark
With CRY-2041 the fringes of CRY-169, CRY-737 and H-093, $2(1+\cos\Delta)$, are now chances: nothing more is done here.

## Verdicts
- **H-129: filled** (computed exactly, symbolic in $\theta$, every chronon state and axis). Rests on: the spin turn by
  $\theta$ is $L_q$, $q=e^{\theta\hat n\cdot L/2}$ (the half turn is $L_a$, ThirdsOnLinks; the Hopf vector turns by
  $\theta$, checked), and on CRY-2041 (weights are chances, up to the continuum premise).
- **H-131: in part.** The formula is exact once two walkers carry total swap $-1$. The record's own sign (CRY-785)
  covers only spin-singlet states, which bunch; the measured same-spin case needs Pauli's sign carried to all states
  (a put-in) plus CRY-785's same second factor (a put-in already counted).
- **H-130: not decided overall.** In part in reading A (spin-one band, boson sign carried: $V=1$ exactly).
  **Broken** in reading C (lonely spin-½ chronon: $V=-1$, a peak), with or without its partner at the source.
  Reading B open: $V=-\cos(\pi\sqrt{1-P})$, needing $P\lesssim0.09$ for the dips measured above 0.99.

## Failed predictions
- Coordinator's P3, form: "visibility $1-P$" for the composite. In the unitary pair-hopping event $V=1-\pi^2P^2/8+\dots$,
  second order in $P$; in the substitution event $P_c=0$ exactly with a loss $P$ of norm. Neither is $1-P$. (Law
  2005's $1-P$ is the two-composite normalisation $\chi_2$, which appears here as the norm $2(1-P)$ of $A^{\dagger2}|0\rangle$.)
- Coordinator's P2 held in its formula but not in its reason: CRY-785's singlet gives bunching, not antibunching; the
  antibunching comes from a sign the records do not give for same-spin states.
- P8 (mine): "below one by order $P$": wrong order, it is $P^2$.
- P1, P4, P5, P6, P7 held.

## Slips
- First composite model moved every $a$–$b$ pair ($K=\sum_{kk'}a^\dagger_{1k}b^\dagger_{1k'}b_{0k'}a_{0k}-$h.c.): it
  mixed the constituents of distinguishable photons and gave them $P(1,1)=0.84$. Not a beam splitter; replaced by the
  pair-specific $K=A_1^\dagger A_0-$h.c. (noted in run.py).
- First Hopf check summed perpendicular components wrongly (an unreadable polynomial); replaced by the exact
  componentwise identity $h(qa)=R_z(\theta)h(a)$.
- A dense eigendecomposition was swapped for `expm_multiply` to keep memory low; sympy's series failed on the
  hyperbolic form ($\cosh(\pi\sqrt{P-1}/2)^2$, equal to $\cos^2(\pi\sqrt{1-P}/2)$, checked at three points to 30 digits).

## Limits
- The event acting on a bound pair (reading B) is a choice of model (three tried, all stated); the purity of light's
  pair is not given by any record.
- "Carried sign" is put in: no record derives that the sign found on internal states is the statistics of the whole
  state (line included); CRY-772 says what would force it (exchange as a full turn of one frame) and it is not done.
- One event, ideal 50:50, no time delay: the dip's shape in delay is the overlap $|\langle1|2\rangle|^2$ of the
  internal (time) states, which is the textbook step and is not derived here.
- The machine's angles are taken as $\theta=2\pi k/n$ for the turns of runs 2221–2222; which plane of an E8 turn the
  chronon's spin sees is not decided.
- Sources from memory, not read: Rauch 1975, Werner 1975, Hong–Ou–Mandel 1987, Liu 1998, Bocquillon 2013, Law 2005,
  Burkard–Loss–Sukhorukov 2000.

## What is put in (ledger)
1. The statistics of two alike walkers is the exchange sign of their internal states, carried to the whole state
   (line included): new as a line here, needed by H-131 and by H-130 (A). Possibly the same as CRY-772's open
   "what would force the sign".
2. CRY-785's same second factor (already counted).
3. CRY-2041's continuum premise (already counted).
4. Reading of light (A, B or C): not a put-in but an open choice that H-130 now tests; C is excluded.

## New relative to
- **CRY-169, CRY-737, CRY-746, H-093**: single-particle fringes; new here is the spinor sign as an exit swap and the
  fringe's independence of the spin state.
- **CRY-772**: its rule, carried to two places, pins only the spin (polarisation) part; the sign of the place part is
  free. First two-place test of it.
- **CRY-785**: its singlet bunches on an event; the antibunching of same-spin electrons is outside what it proves.
- **CRY-820**: its spin-one band is the only reading of light here that gives the dip exactly (with the carried sign).
- **Our lonely chronon / the pair far apart**: excluded as a spin-½ fermion crossing the event (V = −1).
- **H-017 (Pryce)**: the composite reading has a computed visibility $-\cos(\pi\sqrt{1-P})$; Bose behaviour needs
  $P\to0$, as Pryce's objection expects.
- **CRY-2041**: first use of its weights on two particles.

## Lean drafts (text, not built)
```lean
-- H-129: the 4π period
def qTurn (θ : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.cos (θ/2) • 1 + Real.sin (θ/2) • N
theorem re_inner_turn (a : Fin 4 → ℝ) (θ : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) (hN : Nᵀ = -N) :
    a ⬝ᵥ (qTurn θ N *ᵥ a) = Real.cos (θ/2) * (a ⬝ᵥ a)
theorem exit_weight (a : Fin 4 → ℝ) (θ : ℝ) (N) (hN : Nᵀ = -N) :
    ‖(a + qTurn θ N *ᵥ a) / 2‖^2 = (a ⬝ᵥ a) * (1 + Real.cos (θ/2)) / 2   -- (Euclidean norm)
theorem full_turn (N) (hN2 : N * N = -1) : qTurn (2*π) N = -1 ∧ qTurn (4*π) N = 1
-- instance: N = ThirdsOnLinks.Lx (Lx_sq, Lx antisymmetric)

-- H-130/H-131: coincidence on the symmetric / antisymmetric two-particle states
-- ψ_ε(u,v) = (|1u⟩|2v⟩ + ε |2v⟩|1u⟩)/√2, ε = ±1; event U = (1/√2)[[1,1],[1,-1]] on the line
theorem hom_coincidence {d : ℕ} (u v : Fin d → ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ε : ℝ) (hε : ε^2 = 1) :
    coincidence ((U ⊗ U) (psi ε u v)) = (1 - ε * Complex.normSq (inner u v)) / 2
theorem hom_bunch_place {d} (u v) (hu hv) (ε) (hε) :
    weight_on (0,0) ((U ⊗ U) (psi ε u v)) = (1 + ε * Complex.normSq (inner u v)) / 4
-- and with CRY-772's X_a on Fin 2 × Fin 4: every common eigenvector has (L_a ⊗ L_a) ψ = ψ
theorem common_sign_forces_singlet_with_lines (ψ) (s) (h : ∀ a, X a ψ = s • ψ) : ∀ a, (LL a) ψ = ψ
```
