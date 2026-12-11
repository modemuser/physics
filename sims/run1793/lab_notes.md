# Run 1793: one i for all walkers, probed: is the one i the quarter turn of time?

Exploration (2 Dec 2026). A consistency probe of the adoption CRY-857 ("one i for all walkers"). Nothing outside
`sims/run1793/` touched: no registry, no git, no network. `sims/run1793/` was free (`ls`).

## Searched first

`registry.py find` and `seen.py` with: "complex time", "imaginary time turn", "one phase of time", "global phase",
"complex structure commutes", "synchron", "quarter turn time", "Hilbert transform". What exists:

- **CRY-857** (put-in, 2 Dec): one i for all walkers; the i of translations and time is one scalar for the whole
  many-walker field; to be probed against CRY-692 and CRY-785.
- **CRY-854 / run 1790**: as the records stood, real quantum theory (6.83 against 8.49); with ONE central i
  (complex tensor product) the tower's pair is exactly $\Phi^+$ and the functional is $6\sqrt2$. There the central
  i is the complexification scalar $I_c$ of run 1741, put in; $Y = I_cJ$.
- **CRY-724 / run 1741**: the mass law needs only a real $K$ ($K^2=-1$, $KUK^{-1}=U^{-1}$); the tick's OWN
  complex structure $J(k) = A(-A^2)^{-1/2}$, $A = (V-V^{\mathsf T})/2$, exists on the six moving bands, commutes
  with $V$, is absent on the two static bands, and on a cube axis equals $\mathrm{Rev}\,\hat k\cdot L$ exactly (the
  helicity). The central $I_c$ is put in because $V(-k)\ne V(k)$ (no real position-space field for one hand); the
  free two-hand pair has a Majorana real structure $\Sigma_X$ ($\Sigma^2=+1$); the massive pair an antilinear
  $A' = (SK)\,\mathrm{conj}$ with $A'^2=-1$.
- **CRY-692** and `Physics/SpaceTime/ComplexTick.lean` (`no_complex_structure`): no real $J$ with $J^2=-1$
  commutes with a coin $a\,vv^{\mathsf T}-1$; this concerns operators on the eight links (label-wise), not
  functions of the whole step.
- **CRY-675**: a $J$ inside the walk for the family phase not found; "not tried: a J above E8 (complex time)".
- **CRY-552, CRY-559, CRY-831, CRY-836**: the day as an Eichler transformation, a null rotation, a light-front
  boost; frame number conjugate to momentum. **BOT-404** (28 Nov): the day count is the straight of complex
  time, the tick within a day the coil. **MAT-065** (open, 25 Nov): "two χ of one time belong together ... each χ
  brings its own phase, its own complex time": the old form of today's question, never run.
- **BOT-241, BOT-242** (old map): the horizon's mirror as a quarter turn of the rapidity in the imaginary
  direction; identities only.
- **CRY-858 / run 1792**: Hawking's step needs (F), "equilibrium periodic in turned time with one full turn".
- **CRY-849, CRY-850 / run 1786**: $c_0 = (i/\sqrt{12})e^{-i\pi/30}$; reading 6: $i\tau/(1-e^{-i\tau}) =
  \frac{\pi/30}{\sin(\pi/30)}e^{i\pi/30}$; 6b, the linear form with that phase factor, passes (P 0.65).
- `seen.py` "Hilbert transform", "imaginary time turn": nothing. No record has the time quarter turn as an operator.

## What is tested and why

Whether the adopted one i can be a definite object made of time steps alone, whether it is consistent with what is proven, and
which of the places where complex time appears are the same object.

## Predictions (written before computing)

- **PA1.** For ANY real orthogonal step $\mathcal V$ on any net, $J := \mathcal A(-\mathcal A^2)^{-1/2}$,
  $\mathcal A = (\mathcal V-\mathcal V^{\mathsf T})/2$, exists off the eigenvalues $\pm1$, squares to $-1$ there, is
  orthogonal and antisymmetric, commutes with the step and with every operator that commutes with the step
  (translations, symmetries); it equals the series $\frac2\pi\sum_{n\ \rm odd>0}(\mathcal V^n-\mathcal V^{-n})/n$
  (the discrete Hilbert transform in time), which gives 0 on the frequencies 0 and $\pi$. For the scattering walk
  (real in position space) it is exactly the i of translations on every real eigenplane.
- **PA1b.** For $V^*$ the position-space field is complex ($I_c$ put in); there $J_{\rm time}$ = the fibrewise
  $J(k)$ of run 1741, NOT $I_c$; $I_cJ_{\rm time} = S$ is the sign of frequency (a real involution).
- **PA1c.** $J_{\rm time}$ does not commute with label-wise operators that do not commute with the step ($Z$,
  $L_a$, $R_a$): it is central only among operators that commute with the step. Not "central" in run 1790's sense.
- **PA2 (I expect the coordinator's hope to FAIL as posed).** On a cube axis the tower's $J_L = \mathrm{Rev}D_2(L_x,L_x)$
  IS $J_{\rm time}$ on the moving space, so with $J_{\rm time}$ in place of $i$: $Y = J_{\rm time}J_L = -1$ on the
  pair's plane, and $Z$, $JZ$ anticommute with $J_{\rm time}$ (antilinear). The plane is one complex dimension for
  the time quarter turn: no qubit there. Run 1790's $6\sqrt2$ uses $I_c$, whose third setting $Y = I_cJ$ is the sign
  of frequency. Guess: the qubit of run 1790 is the frequency-sign (particle/antiparticle) qubit.
- **PA2b.** On a cube axis the positive frequency $|k|/2$ is twofold (light's two polarisations; $\theta = \omega$ on
  the axis): a genuine complex qubit for $J_{\rm time}$; on it $\Phi^+$ and $6\sqrt2$ follow (complex QM) for any
  state that is $J$-identified. Whether the tower's own pair state can be read there: guess not as written.
- **PA2c.** One time: the canonical i of the joint step $V_1\otimes V_2$ equals $J_1\otimes1 = 1\otimes J_2$ on the
  identified sector (complex tensor product) exactly; on the other sector it is $\mathrm{sgn}(\Theta_1-\Theta_2)\,J_1\otimes1$.
  Two own times: two commuting i's, real tensor product: real QM. The tower's pair: anti-identified for $(J(V^*), J_R)$;
  identified for $(J(V^*), J(V_R))$ if the right hand runs backward (`RightHandIsBackward`): 50 per cent.
- **PA3.** The χ's phase (right multiplication, $R_a$) is a different turn from $J_{\rm time}$ (a left-turn helicity
  on the axis): no exact relation; it does not commute with the coin.
- **PB1.** The quarter turn of $J_{\rm time}$ is at the walker's own frequency, not 7.5 ticks of the day: not the same.
- **PB2.** One i fixes WHICH i turns time in (F), not the periodicity; (F) stays an assumption (regularity).
- **PB3.** $c_a = (1-e^{-i\tau})/(\tau\sqrt{12})$, the chord of one tick over its arc over $\sqrt{12}$: angle exactly
  $\pi/2-\pi/30$, modulus $\mathrm{sinc}(\pi/30)/\sqrt{12} = 0.28815$, inside the window; P score about 0.6.
- **PB4.** The observer's $\alpha\omega$ per tick: an angle against a counted tick, but not $J_{\rm time}$.
- **PB5.** The Gauss sum's $i$ is Milgram's quarter turn from the signature: a quarter turn, not $J_{\rm time}$.
- **PC.** A lapse only rescales positive frequencies; $J_{\rm time}$ (a sign) is unchanged and shared; no observable
  consequence beyond redshifted phases. Peres: $L_a$, $R_a$, $K$ never commute with the step, so they cannot be
  phases of time; the rule "a phase is a function of the step" keeps them out.

## Tested

Files: `partA1.py` (the construction on the scattering walk, a lattice net and a random 4-regular net; the series),
`partA2.py` ($V^*$, $V_R$ fibres on a cube axis and at generic $k$; the tower's pair against the time quarter turns),
`partA3.py`, `partA3b.py` (the light band as a complex qubit; the pair's complex Schmidt values), `partA4.py`, `partA4b.py`
(one time against two, lapses, aliasing; the massive pair's $A'$ against $I_c$ and $J_{\rm time}$; the χ's phase on the
light band), `partB.py`, `partB_fix.py` (the E8 tick's quarter turn; the mixing slope's exact form, scored with
`sims/run1784/lib84.py`; the Gauss sum). Outputs `*.out`, `*_results.json`. Floating point at $10^{-15}$ unless said;
sympy exact or 50 digits where said.

## Results

### A1. The quarter turn of time is a definite real operator (exact in structure; numeric $10^{-15}$)

For any real orthogonal step $\mathcal V$ on a real space of link amplitudes (any net, any number of walkers, one step), let
$$\mathcal A = \tfrac12(\mathcal V - \mathcal V^{\mathsf T}),\qquad J := \mathcal A\,(-\mathcal A^2)^{-1/2}\ \text{on}\ (\ker\mathcal A)^\perp .$$
Then $J^2 = -1$, $J^{\mathsf T} = -J$, $J\mathcal V = \mathcal VJ$, and $\mathcal V = \cos\Theta + J\sin\Theta$ with
$\Theta\in(0,\pi)$ commuting with $J$: the step is $e^{J\Theta}$ with every frequency positive. $J$ commutes with every operator
that commutes with the step (it is a limit of real polynomials in $\mathcal V$, $\mathcal V^{\mathsf T}$). It is unique: on a real
eigenplane turning by $\Theta\in(0,\pi)$ the only orthogonal complex structures commuting with the step are $\pm J$, and
$\Theta>0$ picks $J$. Made of whole ticks:
$$J = \frac{2}{\pi}\sum_{n\ \mathrm{odd}>0}\frac{\mathcal V^{\,n} - \mathcal V^{-n}}{n}$$
(the discrete Hilbert transform in time: on a plane, $\frac{2}{\pi}\cdot 2\sum_{n\ \rm odd}\frac{\sin n\Theta}{n} = 1$ for
$0<\Theta<\pi$); on the frequencies $0$ and $\pi$ the series gives $0$ exactly. Mode by mode $J = \mathcal V^{\pi/(2\Theta)}$: the
state a quarter of its own period later. Computed:

| step | dim | kernel ($\pm1$) | $\lvert J^2+P\rvert$ | $\lvert[J,\mathcal V]\rvert$ | translations | label-wise ops |
|---|---|---|---|---|---|---|
| scattering walk, tetrahedral net $\mathbb Z^3/4$ | 256 | 128 | $7\times10^{-16}$ | $6\times10^{-16}$ | $\lvert[J,T_a]\rvert\le8\times10^{-16}$ | swap of two links 0.25, coin 0.38: do not commute |
| scattering walk, random 4-regular net (40 places, no lattice) | 160 | 82 | $6\times10^{-16}$ | $6\times10^{-16}$ | none | |

Series error in operator norm: $9.6\times10^{-2}$, $1.3\times10^{-2}$, $1.1\times10^{-3}$, $1.3\times10^{-4}$ for $n\le 11, 101, 1001, 10001$
(as $1/n$); on the kernel $2\times10^{-16}$. **The i of translations is the i of time** on the scattering walk: on all 128 real
eigenplanes tested, $T_x = \cos k_x + \sin k_x\,(\pm J)$ exactly, the sign set by the sense of the frequency. This is the standard
positive-frequency complex structure of a real field (Segal; Ashtekar and Magnon; Kay and Wald), here on a discrete step:
a known construction, made exact on the tower's walks.

(a) $J^2=-1$: yes, off the frequencies $0,\pi$. (b) Commutes with the step, translations and every symmetry of the step: yes;
with label-wise operators that do not commute with the step: no. So it is central only in the algebra of operators that commute
with $J$; an observable for this i must be $J$-linear (its $J$-linear part is $(M - JMJ)/2$). (c) Exists for $V^*$: yes,
fibre by fibre it is run 1741's $J(k)$ (for one hand the position-space field is complex, so $J$ acts on the realified field and
commutes with the put-in scalar $I_c$); for the scattering walk directly on the real field. (d) Fails exactly on the frequencies
$0$ and $\pi$: the flat bands and static modes (half of the scattering walk's space on the tetrahedral net, 82 of 160 on the
random net, two of eight on each fibre of $V^*$). There nothing turns, the series gives $0$, and no i exists; a complex structure
there would be a put-in. Not at the Weyl points only: on whole bands.

**Theorem-in-waiting (A1).** *Let $V$ be a real orthogonal matrix with $V - V^{\mathsf T}$ invertible. Then
$J = A(-A^2)^{-1/2}$, $A = (V - V^{\mathsf T})/2$, satisfies $J^2=-1$, $J^{\mathsf T}=-J$, $JV=VJ$, $V = C + J|S|$ with
$C = (V+V^{\mathsf T})/2$, $|S| = (-A^2)^{1/2}$ positive definite and commuting with $J$; every $T$ with $TV = VT$ has $TJ = JT$;
and $J$ is the only orthogonal complex structure commuting with $V$ for which $V - C$ is $J$ times a positive operator.*
(Finite dimensions; Mathlib has the square root of a positive semidefinite matrix. Not written; name not checked.)

### A1b. The put-in central i of runs 1741 and 1790 is not the time i (exact in structure; numeric)

On the realified complex field of $V^*$ (and of the massive pair), $I_c$ (the complexification scalar) and $J_{\rm time}$ commute,
and $S := I_cJ_{\rm time}$ is a real symmetric involution on the turning part: the sign of frequency. Checked: on the fibre,
$\langle iJ\rangle = \mp1$ on eigenphases $\pm0.5$, $\pm2.64$; on the massive pair (8 momenta closed under $k\to-k$, $m=0.7$)
$\lvert[I_c,J_{\rm time}]\rvert = 2\times10^{-15}$, $\lvert S^2-P\rvert = 1\times10^{-15}$. So
$$I_c = -J_{\rm time}\,S:\qquad I_c = J_{\rm time}\ \text{on one sense of frequency},\quad I_c = -J_{\rm time}\ \text{on the other}.$$
In field language: $J_{\rm time}$ is the quantum i (particles and antiparticles both of positive frequency), $I_c$ is the phase
rotation of the charge, $+i$ on particles and $-i$ on antiparticles. Run 1741 put $I_c$ in because $V(-k)\ne V(k)$: the one-hand
field has no real form, i.e. it is charged. (The massless two-hand pair has a real form, $\Sigma_X$, so there $J_{\rm time}$ acts on a
real field as for the scattering walk; not computed separately here.)

### A2. The tower's pair and analysers against the time i (numeric $10^{-15}$)

On a cube axis $k = (k_x,0,0)$, for every $|k|$ tried (0.3, 1, 2, 2.9):
- $J_{\rm time}(V^*) = P\,J_L\,P$ exactly ($3$ to $8\times10^{-16}$), $P$ the projector on the six moving dimensions; $J_{\rm time}(V_R) = +P\,J_RP$.
  So the Bell instance's $J$ IS the time quarter turn on the moving part. Then $Y = J_{\rm time}J_L = -1$ there: with the time i in
  place of $I_c$, run 1790's third setting is a constant. **The coordinator's hoped-for check fails as posed.**
- $e_0$ has a quarter of its weight ($|(1-P)e_0| = 1/2$) on the two static bands, where no time i exists. The pair's weight:
  static $\times$ static $1/16$, moving $\times$ static $3/16$ twice, moving $\times$ moving $9/16$.
- $Z$ neither commutes nor anticommutes with $J_{\rm time}$ ($\lvert ZJ+JZ\rvert = 0.5$, $\lvert ZJ-JZ\rvert = 1.5$); on the light band
  (below) $Z$ and $JZ$ have no compression at all: they carry the light band entirely into other bands.
- The pair's moving part is **anti-identified** for the two walkers' own time quarter turns: its weight sits on frequency pairs
  $(\pm\Theta,\mp\Theta)$ (eigenphase pairs $(0.5,-0.5)$ and $(-0.5,0.5)$ at weight $1/8$ each, etc.). Read with the right
  walker's time run backward, $-J(V_R) = J(V_R^{-1}) = T_1J(V^*)T_1^{\mathsf T}$ (checked to $4\times10^{-16}$: the right hand is the
  left run backward, `RightHandIsBackward`), the whole moving part ($9/16$) is in the identified sector, and there it is a
  **complex product state**: complex Schmidt values $(0.75, 0, 0)$ on $\mathbb C^3\otimes\mathbb C^3$ (and $(0.5,0)$ on the light
  bands). By hand: with $i_L = J_L$ and $i_R = -J_R$, in the complex tensor product $(J_Le_0)\otimes(J_Re_0) = (i_Le_0)\otimes(-i_Re_0) = -i^2\,e_0\otimes e_0 = e_0\otimes e_0$,
  so the turning part of $\psi$ is $\sqrt2\,e_0\otimes e_0$ (projected): the real "Bell state" on the planes $\mathrm{span}(e_0, Je_0)$ is the
  realification of one complex amplitude per walker.

So, with the time i: the tower's pair (CRY-778) is not entangled on its turning part, and its analysers are not observables of
the quantum theory whose i is the quarter turn of time. What run 1790's $6\sqrt2$ used is $I_c$, and its third setting
$Y = I_cJ_L$ is (on the moving part) the frequency sign $S$; $\langle Y\otimes Y\rangle = -1$ says the two walkers turn in opposite
senses. On states where every walker has positive frequency, $\langle S\otimes S\rangle = +1$ identically, so that qubit does not exist
there. In field language run 1790's qubit is particle against antiparticle, which charge superselection forbids superposing.

### A2b. The tower does supply a complex qubit for the time i: the light band on a cube axis (numeric $10^{-15}$)

On the axis the light frequency $|k|/2$ is twofold ($\theta = \omega$ there): a real 4-dimensional band $E$, i.e. $\mathbb C^2$ for
$J_{\rm time}$. Of the tower's label-wise operators, $\mathrm{Rev}$, $D_2(L_x,L_x)$, $D_2(R_a,R_a)$ ($a = x,y,z$),
$\mathrm{Rev}\,D_2(R_y,R_y)$, $\mathrm{Rev}\,D_2(R_z,R_z)$ and $S_8$ keep $E$ and are exactly $J$-linear there;
$D_2(L_y,L_y)$, $D_2(L_z,L_z)$, $\mathrm{Rev}D_2(L_y,L_y)$, $\mathrm{Rev}D_2(L_z,L_z)$ are exactly antilinear; $Z$, $J_LZ$, $\mathrm{Rev}Z$,
$D_2(L_a,-L_a)$ leave $E$ entirely. The $J$-linear ones generate the real algebra of dimension 8, i.e. $M_2(\mathbb C)$: a full
qubit. Exactly:
$$\sigma_a := -J\,D_2(R_a,R_a)\big|_E,\qquad \sigma_a^{\mathsf T} = \sigma_a,\ \sigma_a^2 = 1,\ \{\sigma_a,\sigma_b\} = 0\ (a\ne b),\ \sigma_x\sigma_y = J\sigma_z$$
($0.0$ in floating point): Pauli's matrices with the time i as their i, built from the right turns. On two such qubits any
$J$-identified maximally entangled state gives Renou's functional $6\sqrt2$ with $J$-linear settings (complex quantum theory; not
recomputed, it is the textbook value already checked in run 1790). The state is a put-in, as CRY-778 was; the tower's present pair
is not it.

### A2c. One time against two (numeric $10^{-15}$; exact by hand)

Two walkers, real fields $W_1$, $W_2$ (random 4-regular nets of 8 places each), joint step $V_1\otimes V_2$, joint quarter turn
$J_{\rm pair}$. The real tensor product splits by $J_1\otimes J_2 = \mp1$:
- **identified sector** ($J_1\otimes1 = 1\otimes J_2$, the complex tensor product): the frequencies add, and
  $J_{\rm pair} = J_1\otimes1 = 1\otimes J_2$ exactly where $\Theta_1+\Theta_2<\pi$ ($3\times10^{-16}$ with lapses 0.7, 0.3); where
  $\Theta_1+\Theta_2>\pi$ it is $-J_1\otimes1$: on 12 random planes each, 28 of 72 identified dimensions flipped, exactly the count
  predicted by $\Theta_1+\Theta_2>\pi$ (`partA4b.py`). Whole ticks alias the summed frequency past half a turn a tick.
- **other sector** ($J_1\otimes1 = -1\otimes J_2$): the frequencies subtract; $J_{\rm pair} = \mathrm{sgn}(\Theta_1-\Theta_2)\,J_1\otimes1$
  ($(J_{\rm pair}J_1)^2 = 1$ to $10^{-16}$; 40 dims each sign with equal lapses), undefined where $\Theta_1 = \Theta_2$ (18 dims).

So: **"each walker its own time"** gives two commuting quarter turns $J_1\otimes1$, $1\otimes J_2$ on the real tensor product and
nothing identifies them: real quantum theory in Renou's sense (run 1790's R'). **"One time"** gives one quarter turn $J_{\rm pair}$;
the statement "one i for all walkers" is then exactly: the joint state lies where a quarter turn of either walker's own clock does the
same as a quarter turn of the other's, $J_1\psi = J_2\psi$; that is the complex tensor product, on which the one $J_{\rm pair}$ is that
common i (below the aliasing bound). One time alone does not force the state into that sector (the other sector also has positive
joint frequency where $\Theta_1>\Theta_2$); what forces it is that every walker's frequency is positive for the one i, i.e. one sense
of time for all. What in the tower forces one $t$: the tick is one turn of the nine reflections for all roots at once (CRY-252,
Lean): one step count for everything. That gives one step, hence one $J$ of the whole step; it does not by itself pick the sector.

For two light-band walkers on an axis each frequency is $|k|/2\le\pi/2$, so $\Theta_1+\Theta_2\le\pi$: the identification is
exact at every momentum; it aliases only for walkers on the $\pi-\theta$ band. A lead, from the aliasing.

### A3. The χ's phase and the walk's $K$ against the time i (numeric; by hand)

- The χ's phase $q\mapsto qe^{i\varphi}$ is a right multiplication, the right turns $R_a$ (CRY-844). On the light band
  $D_2(R_a,R_a)|_E = J\sigma_a$: orthogonal to $J$ ($\langle M,J\rangle = 0$), $J$-linear, commuting with the step on $E$. So the
  χ's phase there is $e^{\varphi J\sigma_x}$: a turn of the qubit about one axis (opposite phases on the two $\sigma_x$
  eigenstates), **not** the time i and not a rate of it. No exact relation $D_2(R_x,R_x) = \pm J$ anywhere tested. On the whole fibre
  the $R_a$ do not commute with the coin (CRY-692), so off the light band of an axis they are not even symmetries.
- The walk's $K$ (CRY-724, 726, 734): $K$ inverts the step, so $KJ_{\rm time}K^{-1} = J(U^{-1}) = -J_{\rm time}$: $K$ is antilinear,
  a time reversal (run 1741's finding that $K$ anticommutes with $\mathrm{diag}(J_L,J_R)$ is this). With mass the step is
  $W = (c - sK)U$ and the one i is $J_{\rm time}(W)$, a new quarter turn, not $\mathrm{diag}(J_L,J_R)$.

### B1. The tick as a turn (exact; numeric $10^{-15}$)

The E8 part $W$ of the nine-turn (order 30, eigenvalues $e^{2\pi im/30}$, $m = 0,\pm6,\pm10,\pm12,15$) has its own quarter turn on
six of eight dimensions, as a finite sum of whole ticks:
$$J(W) = \frac1{15}\sum_{n\ \mathrm{odd}<30}\cot\frac{n\pi}{30}\;W^{\,n},\qquad \frac1{15}\sum_{n\ \rm odd}\cot\frac{n\pi}{30}\,e^{2\pi imn/30} = i\ (m = 6,10,12),\ 0\ (m = 0,15)$$
(difference $3.5\times10^{-15}$; the character sums at 15 digits). No i on $b$ (the day vector, $m=0$) and on $m=15$. Mode by mode
the quarter turn is $W^{15/(2m)}$: $1.25$, $0.75$, $0.625$ ticks; for one turn a day it would be $7.5$ ticks. **The i is never a whole
number of ticks; it is an exact weighted sum of odd numbers of whole ticks.** The walker's $J_{\rm time}$ is the same construction
on a different step (the walk's, at E12, CRY-831): **not the same object as the day's turn**, same kind. Whether the walker's step is
a function of the nine-turn is not settled anywhere; until it is, the two i's are two.

### B2. Temperature, assumption (F) (by hand)

With one i, "turned time" is time multiplied by the one i: on $(W, J)$ the step is $e^{J\Theta t}$, and
$e^{J\Theta\,(J\beta)} = e^{-\Theta\beta}$, so the Boltzmann weight is the step taken for a turned time $J\beta$. The "one full turn"
of (F) is the period of the one i itself: $e^{2\pi J} = 1$ because $J^2=-1$. What one i does NOT give: that near the place where
the clock vanishes, the local time translation (the boost) turned by $J$ closes into a rotation, i.e. that the state is regular there.
That is the assumption, in the standard form: the vacuum of the one i (the state with no positive-frequency excitation) is
invariant under the horizon's boost; then Bisognano and Wichmann give KMS at $2\pi/\kappa$ (from memory: needs exact boost
invariance and positivity). The walk has a Lorentz defect and the day is a null rotation (CRY-559, CRY-836), not a hyperbolic
boost; so (F) is **not** made a consequence. It is restated: (F) = "the one i's vacuum is boost-invariant at the horizon";
what one i removes is only the separate choice of which i turns time.

### B3. The mixing slope (exact; scored)

Exactly (50 digits; and by hand $1-e^{-it} = 2\sin\frac t2\,e^{i(\pi/2-t/2)}$):
$$\frac{i\tau}{1-e^{-i\tau}} = \frac{\tau/2}{\sin(\tau/2)}\,e^{i\tau/2},\qquad \tau = \frac{2\pi}{30},$$
$$c_a := \frac{1}{\sqrt{12}}\cdot\frac{1 - e^{-i\tau}}{\tau} = \frac{i/\sqrt{12}}{\;i\tau/(1-e^{-i\tau})\;} = \frac{\sin(\pi/30)}{(\pi/30)\sqrt{12}}\,e^{i(\pi/2-\pi/30)} .$$
The chord of one tick, $1-e^{-i\tau}$, divided by its arc $\tau$: the whole-tick difference of the phase over its smooth derivative.
In it the $i$ and the half tick are one object, the direction of a chord, $\pi/2-\tau/2$; nothing multiplies an $i$ in.

| $c$ | $\lvert c\rvert$ | arg | in window | P $\chi^2$ (max) | W $\chi^2$ |
|---|---|---|---|---|---|
| $c_0 = (i/\sqrt{12})e^{-i\pi/30}$ (the lead) | 0.288675 | $\pi/2-\pi/30$ | yes | 0.599 (0.52) | 0.472 |
| $c_a$ = chord / arc / $\sqrt{12}$ | 0.288148 | $\pi/2-\pi/30$ | yes | 0.684 (0.59) | 0.520 |
| $c_b = (i/\sqrt{12})\,\overline{\mathrm{EM}}$ | 0.289203 | $\pi/2-\pi/30$ | yes | 0.650 (0.48) | 0.483 |

All three pass; the data do not separate them (as runs 1785 and 1786 said). **$c_a$ is exactly run 1786's candidate 3d**,
$(i/\sqrt{12})\langle e^{-i\tau u}\rangle$ (difference 0 at 50 digits): not new as a number; new is only the reading that the $i$
cancels, $c_a = (1-e^{-i\tau})/(\tau\sqrt{12})$, so the slope is "one tick's chord over its arc, shared over the twelve".
Still put in: the $1/\sqrt{12}$ (u's amplitude over the twelve, CRY-850, or $1/|w|$); the linear form $1 + cF$; why this factor
multiplies the frames a day $F$. And this $i$ is the $i$ of the circle the day is drawn on, the day's angle $2\pi/30$; the walker's
$J_{\rm time}$ does not enter. A structural reading, not a derivation.

### B4. The observer's angle (by hand)

$\Delta\phi = \alpha\omega$ radians a tick (BOT-126) is a smooth angle against a counted tick, like $\tau$ in B3 and the walker's
$\Theta$: the same KIND (a rate). The one i is not a rate; it is the direction of turning. The observer's angle would be
$e^{J\phi_T}$ only if it were a felt phase, which the map rejects (BOT-126: as a felt phase it gives no falling). **Not the same.**

### B5. The Gauss sum of E12's glue (exact)

$1 + 2e^{2\pi i/3} = i\sqrt3$; by Milgram $\Gamma/\sqrt{|D|} = e^{2\pi i\sigma/8}$ with $\sigma = 10 \equiv 2$: exactly $i$. That $i$ is
the phase the Fourier transform (the modular $S$, $S^2 = -1$ on the period lattice: itself a complex structure, a quarter turn)
gives a lattice's theta series. For a classical oscillator the quarter turn of time IS the map $(x,p)\mapsto(-p,x)$ whose quantization
is the Fourier transform; so the Gauss sum's $i$ is a quarter turn of the same kind, on the modular circle. Whether the modular
parameter is the tower's time: not shown. **Same kind, not shown to be the same.**

### C. What would break it (numeric; by hand)

- **Lapse.** $J_{\rm time}$ depends only on the sense of each frequency, so a lapse $N>0$ (frequencies $\Theta\to N\Theta$) leaves it
  unchanged while $N\Theta<\pi$; checked with lapses $(1, 0.5)$, $(0.7, 0.3)$: the identified-sector identity holds exactly when no
  summed frequency passes $\pi$. Two walkers at different heights share the one i; their relative phase advances at
  $N_1\Theta_1 - N_2\Theta_2$, the standard gravitational dephasing: **no observable beyond standard physics** from "one i". Where the
  clock stops ($N\to0$) every frequency goes to $0$ and the time i ceases to exist (the kernel): at a horizon there is no quarter turn.
  The one sharp lattice effect: aliasing, $J_{\rm pair} = -J$ where summed frequencies exceed half a turn a tick (a lead).
- **Peres (quaternionic quantum theory).** Exact, by hand: if $j$ commutes with the step then $j$ commutes with $J_{\rm time}$ (a
  function of the step); so no operator that commutes with the step anticommutes with $J_{\rm time}$ (on the turning part), and no
  quaternionic structure in Adler's sense (a $j$ anticommuting with $i$ and commuting with the dynamics) exists for the time i.
  Every antilinear operator must reverse the step: a time reversal (as $K$ is). Checked on the massive pair: $A' = (SK)\,\mathrm{conj}$
  has $A'^2 = -1$, commutes with the step ($2\times10^{-16}$) and with $J_{\rm time}$ ($1\times10^{-15}$), anticommutes with $I_c$ (0):
  for the time i it is a linear symmetry (charge conjugation), for $I_c$ an antiunitary symmetry with square $-1$ (Kramers type;
  quaternionic only if every observable commuted with it, which nothing says). **The rule that keeps the quaternion's other units out:
  a phase is the one i, $J_{\rm time}$; any other square root of $-1$ among the tower's operators is either $J$-linear (a symmetry
  generator, $J\sigma$, like $D_2(R_a,R_a)$ on the light band) or antilinear (a time reversal, like $K$); neither is a phase.** It is
  a theorem for the time i, not a rule to be imposed. Run 1790's $4\sqrt2$ (the other hand's spin as a per-walker i) breaks it: it
  used $D_2(R_z,R_z)$, which is $J\sigma_z$, as a phase.

## D. Verdict

1. **It can be made to work, with a definite i.** The one i is the quarter turn of time of the one step,
   $J = \frac2\pi\sum_{n\ \rm odd}(\mathcal V^n-\mathcal V^{-n})/n = \mathcal A(-\mathcal A^2)^{-1/2}$: unique, made of whole ticks,
   commuting with the step, every translation and every symmetry, one for all walkers because there is one step. On a real field
   it is exactly the i of translations and of time (computed on the scattering walk). It needs: (i) one step for everything (the
   tower's tick, CRY-252); (ii) every walker of positive frequency for it, i.e. one sense of time for all (this is what puts many
   walkers in the complex tensor product; one step alone does not); (iii) observables that commute with it; (iv) states off the
   frequencies $0$ and $\pi$, where no i exists; (v) summed frequencies below half a turn a tick.
2. **One sentence a paper could print:** *Complex time is the turning of the one step: the imaginary unit is the quarter turn of time,
   the operator that carries every mode a quarter of its own period ahead, $J = \frac2\pi\sum_{n\ \mathrm{odd}}(\mathcal V^n - \mathcal V^{-n})/n$;
   it is the same for every walker because there is one step, and a joint state is complex-linear in it exactly when a quarter turn of
   any one walker's clock acts as a quarter turn of every other's.*
3. **What it costs (the sharp finding).** The central i of runs 1741 and 1790 ($I_c$) is not this i: $I_c = -J_{\rm time}S$, the charge's
   phase. Run 1790's $6\sqrt2$ came from $I_c$, with the frequency sign as the qubit. With the time i the tower's present Bell
   instance (CRY-735, CRY-100, CRY-097, the pair of CRY-778) is not a Bell experiment of that quantum theory: its $J$ is the time i
   itself, its analysers $Z$, $JZ$ are not observables for it, a quarter of each walker's state does not turn, and the turning part of
   the pair is a complex product state. The tower does supply what is needed: the light band on a cube axis is a qubit for the time i,
   with $\sigma_a = -J D_2(R_a,R_a)$ exact Pauli matrices; a Bell pair put there gives $2\sqrt2$ and $6\sqrt2$ as complex quantum theory.
   So the Bell instance must be re-based onto the light band, with its pair state put in anew.
4. **Same object or not:** the walker's quarter turn and the E8 tick's quarter turn ($J(W) = \frac1{15}\sum\cot\frac{n\pi}{30}W^n$) are the
   same construction on two steps; one object only if the walk's step is a function of the nine-turn (open). The mixing slope's $i$
   and half tick are one chord of one tick of the day: the day's circle, not the walker's $J$. The observer's $\alpha\omega$: not the
   same (a rate, not a felt phase). The Gauss sum's $i$: a quarter turn of the modular circle, same kind, not shown the same. The χ's
   phase: not the time i (on the light band it is $J\sigma_x$, a turn of the qubit).
5. **Still assumed:** that every walker has positive frequency for the one i (one sense of time); the pair state; (F) restated as
   boost invariance of the one i's vacuum at a horizon; the $1/\sqrt{12}$ and the linear form of the slope; what happens on the flat
   bands and static modes.

## Predictions against results

- PA1 held (the size of the kernel, half of the scattering walk's space on the tetrahedral net, was not predicted).
- PA1b, PA1c held.
- PA2 held: the coordinator's check "J_time makes the pair $\Phi^+$" fails. Not predicted: that the pair's turning part is a complex
  product state, and that a quarter of each walker's weight is static.
- PA2b held; not predicted: that the right turns give exact Pauli matrices for the time i.
- PA2c held, with an unpredicted correction: aliasing flips $J_{\rm pair}$ where $\Theta_1+\Theta_2>\pi$. My 50 per cent guess
  (anti-identified for the forward ticks, identified for the transported i) held.
- PA3 held. PB1 held (the finite cotangent sum not predicted). PB2: by hand, as predicted. PB3 held in number, but **not new**:
  $c_a$ is run 1786's 3d. PB4, PB5 held. PC held.
- **Failed**: "$L_a$, $R_a$, $K$ never commute with the step": the $R_a$ do commute with the step on the light band of a cube axis
  (restricted there); the rule had to be restated (J-linear generators are allowed as symmetries, never as phases).

## Exact / numeric / by hand

- Exact in structure (finite-dimensional spectral theory), checked numerically at $10^{-15}$: A1, A1b, A2, A2b, A2c, A3, B1, C (A').
- Exact (sympy, 50 digits): B3's identities; B1's character sums (15 digits); B5's Gauss sum.
- By hand: the series formula's coefficient (checked numerically as $1/n$ convergence), uniqueness, the Peres theorem, B2, B4, B5's
  reading, the field-language readings (charge, particle and antiparticle, superselection).
- Scores: numeric (run 1784's scorer).
- From memory, not checked here: Segal, Ashtekar–Magnon, Kay–Wald as the source of the positive-frequency complex structure;
  Bisognano–Wichmann's hypotheses; Adler's quaternionic quantum theory; Milgram's formula (used as run 1786 did).

## Slips

- First run of `partA1.py`: kernel tolerance $10^{-9}$ on $\sqrt{\cdot}$ counted numerical noise as turning ($\lvert J^2+P\rvert = 0.44$);
  fixed to $10^{-6}$ (as run 1741). No number reported from the first pass.
- `partB.py`'s sympy `simplify` returned False on a true identity; confirmed at 50 digits in `partB_fix.py`.
- `partA4.py` printed "quaternionic in Peres' sense" for $I_c$; that overstates: it is a Kramers-type antiunitary symmetry; corrected
  above (C).
- Importing `partA3.py` from `partA3b.py` and `partA4.py` reran it and rewrote `A3.out` with the same content.

## Limits

- Fibres at fixed momentum for $V^*$; the position-space realified field was built only for the massive pair on 8 momenta closed
  under $k\to-k$, not on a full grid. The massless pair's real form was not built.
- The light-band qubit exists on cube axes, where $\theta = \omega$; off the axes the light band splits (not followed here).
- The Renou value on the light-band qubit is the textbook complex value, not recomputed with tower operators as settings.
- (F) and its reduction to boost invariance: argued, not computed; the walk's boost and vacuum were not built.
- Nothing in Lean; no hostile read.

## Leads (not results)

- The aliasing bound: one time identifies two walkers' i's only while their summed frequency is below half a turn a tick.
- The flat bands carry no i at all: a sector of the walk with no quantum phase.
- The right turns (the χ's phase family, the "second factor") are the Pauli matrices of the light band's qubit for the time i.
