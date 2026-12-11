# Run 1775: is a frame number position-like or momentum-like?

2 Dec 2026. A pinpointed probe of the coordinator's reading ("a frame number is a count of turns, a
phase; the 240 amounts in a frame are amplitudes for a frequency; four frame numbers are the four
components of momentum; position is the Fourier transform of what the frames hold"), against the
records that treat the same numbers as places (the dossier: $n_1 = -\delta$, one frame up is one
link back; CRY-576, CRY-632: a root is a step, $\xi$ its conjugate; CRY-129, CRY-241: a place is a
shift by a vector of E8). Exact arithmetic (Python integers, `fractions`, sympy). No registry, Lean
or git change; everything lives in this folder.

## Searched first

`registry.py find` and `seen.py` with two sets of words (the long phrases returned nothing; short
pairs did): "frame momentum", "frame phase", "spectral flow", "light-front", "dual lattice",
"Kaluza", "frame position", "Fourier frame", "conjugate".

- **frame momentum**: CRY-677 only ("one frame is one link $n_1$ ... an amplitude one frame on gains
  $e^{i(k\cdot s_1-\nu)}$ ... a frame is a phase (a reading from CRY-607: frame momentum
  $\kappa=-\nu$)"). So an earlier record already treats a frame as a **translation** along a link and
  its phase $e^{-i\nu}$ as the momentum: the position reading.
- **light-front**: CRY-266, CRY-292 (Newton and Einstein forms in Lean, "light-front identities are
  textbook"), CRY-559 (the day as the light-front Galilean boost), CRY-289.
- **spectral flow**, **dual lattice**, **frame position**, **Fourier frame**: nothing in the registry
  or the notes. The spectral-flow match is new to the records.
- **Kaluza**: CRY-404, CRY-408, CRY-576, CRY-632 (charge as Kaluza-Klein momentum "not tested",
  CRY-632 open), CRY-663, CRY-673.
- Also read: CRY-285 (energy's two seats: $f$ as light-front energy against $\omega=\langle a,T\rangle$
  as Doppler shift; no SM charge is day-invariant off the stack in any of 256 orders), CRY-607 (Lean:
  the wave phase is $\sum_i p_i v_i$ with $v_i$ the link coordinates of a place and
  $p_i = k\cdot s_i-\nu$), CRY-208 (rebase: no still count on the stack's roots makes a field with a
  source), and the 25 records of the brief, the frame dossier, and the Lean headers of `Nine`, `Ten`,
  `WebMotion`, `TurnHoldsOneHop`, `DayClosedForm`, `ChargeAbove`, `GaugeAnomaliesAndChirality` (the
  $B-L$ vector), `Physics/SpaceTime/RuleInTimeOnLinks`, `Physics/SpaceTime/WaveEquationOnLinks`.

What the search says before any computation: the records already hold BOTH readings. CRY-263/269 read
the stack's numbers as kept amounts that add in meetings (charge-like, "frequency"); CRY-576/632/607
and CRY-677 read lattice vectors as places and steps, with $(p,\xi)$ as momenta. Nobody has written
the dictionary.

## Predictions (written before computing)

P1. Every lattice coordinate ($x$, $n$ or $f$, $L$, $c_j$) adds in every meeting, because each is a
linear function of the vector. The test is exact and does **not** discriminate: displacements add
along a path just as momenta add at a vertex.

P2. E10, the translations $t_u$ (`shiftBy`): on the stack ($L=0$) the E8 part $x$ is untouched and the
frame moves by $x\cdot u$; on the places ($L=1$) $x\mapsto x+u$. So $x$ is a label at level 0 and a
position at level 1; the frame is shifted at both.

P3. The form pairs a stack root $(\alpha,0,n)$ with a place $(x,1,f)$ as $\alpha\cdot x-n$ (up to sign);
so the root is at right angles to the place exactly when $n=\alpha\cdot x$: the frame number is the
number of whole turns of the plane wave $\alpha$ at the place $x$ (this is CRY-241 `perp_set`
re-read). Relative to the places, a stack root is a wave: $\alpha$ its wave vector (momentum-like),
$n$ its phase in turns (shifted by translations, position-like).

P4. The day on the web equals the light-front boost exactly with
$(p_\perp,p^+,p^-,v)=(x,L,f,T_{\rm day})$ and $\tfrac12|v|^2=15$; it equals spectral flow with the
level $k$ played by $L$, $L_0$ by $f$, the Cartan weight by $x$.

P5. E12's lattice is $E_8\oplus M$ exactly ($\det=-3$); $M$ has Gram $-(J-1)$, $\det M=-3$, so $M$ is
not self-dual, $M^*/M\cong\mathbb Z/3$, $G^{-1}=1-J/3$; the coefficient $c_j$ is the pairing with the
dual vector $n_j-w/3$, and the pairing with $n_j$ is $c_j-T$ ($T=\sum c_k$).

P6. Thirty turns of the nine mirrors acting on all of E12 equal the Eichler map $E(\delta_1,b)$ with
$b=\pm T_{\rm day}$; $D_j$ changes only $c_j$ (by $e\cdot b$ on link $j$, by $e\cdot b+15$ off it) and
the E8 part (by $b$, off the link); the pairing with $n_j$ is unchanged.

P7. The day is not thirty ticks of the walk: each hop changes $T$ by $\pm1$, so thirty hops change $T$
by an even number, while the day moves a link-1 walker by $e\cdot b$ links, odd for 112 of the 240
kinds. And $D_1$ sends no off-link step to a step.

P8. At E12 the frame numbers along the links are the walk's place coordinates ($-c_j$), and the walk's
momenta $p_j$ are their Fourier conjugates: the coordinator's sentence must be turned round.

P9. The 28 roots with $f=0$ are an $A_1+A_2+A_4$, but NOT the weak $A_1$ nor the colour $A_2$ (the
weak wires read $0,\pm3$ and the colour wires an odd ladder, so the weak root has $f=\pm3$ and colour
roots $f=\pm2,\pm4$). They are not the standard model's gauge roots.

P10. In none of the 256 orders is $f$ on one generation's sixteen exactly proportional to $Q$, $Y$ or
$B-L$ (the colour part of $b$ is never nought, so $f$ differs between colours of one quark).

## Tested and results

Files: `probe.py` (output `probe_output.txt`, `results.json`, the named table of all 240 roots
`frames_a_day_named.json`), `followup.py` (output `followup_output.txt`). Conventions: Bourbaki/Mathlib
nodes, E8 Cartan `E8lit` of `Physics/Billiard/Ten`, closing node on node 8, nodes 10 to 12 continuing the
chain; $\delta_1=\delta$, $\delta_{j+1}=\delta_j+\alpha_{9+j}$, $n_j=-\delta_j$.

**Every prediction P1 to P10 held. None failed.** Unpredicted findings are marked *new*.

### Setup at E12 (exact)

- Gram of the links $n_j\cdot n_k = -1$ ($j\ne k$), $0$ ($j=k$): $G = 1-J$. The basis
  $(\alpha_1,\dots,\alpha_8,n_1,\dots,n_4)$ has determinant $1$ in simple-root coordinates, so
  $Q(E_{12}) = Q(E_8)\oplus M$ exactly, $\det C_{12} = \det M = -3$.
- $G^{-1} = 1 - J/3$; the dual vectors are $n_j^* = n_j - w/3$, $w=\sum n_k$, $w\cdot w=-12$; $M^*/M\cong\mathbb Z/3$.
- For $v = e + \sum_k c_k n_k$: $\langle v,n_j\rangle = c_j - T$ with $T=\sum_k c_k$, and $c_j = \langle v,n_j^*\rangle$;
  $\sum_j\langle v,n_j\rangle = -3T$ (200 random vectors).

### A. The dictionary (exact unless marked)

1. **Meetings (P1, exact, non-discriminating).** 22,400 E9 meetings (pairing $-1$) and 4,833 E12
   fusions of light roots on two links: every coordinate adds. Every coordinate is linear, so this
   holds for displacements along a path as much as for momenta at a vertex: the test cannot tell the
   two apart.
2. **Translations on the web (P2, exact; Lean `shiftBy`).** For $u$ in E8's lattice,
   $t_u:(x,L,f)\mapsto(x+Lu,\,L,\,f+x\cdot u+\tfrac L2|u|^2)$. Level 0: $x$ untouched, $f$ shifted by
   $x\cdot u$. Level 1: $x\mapsto x+u$, $f$ follows ($f=\tfrac12|x|^2-1$). So $x$ is a **label** on the stack and
   a **position** on the places; the frame is shifted on both.
3. **The stack as waves on the places (P3, exact, all 2401 places of norm up to 4).**
   $$\langle(\alpha,0,n),(x,1,f)\rangle = \alpha\cdot x - n .$$
   A stack root is at right angles to the place $x$ exactly when $n=\alpha\cdot x$ (240 per place, CRY-241
   `perp_set`). Read: the stack root $(\alpha,n)$ is the wavefront $\{x:\alpha\cdot x=n\}$ (textbook: an affine
   root is an affine function, its zero set a mirror of the affine Weyl group). $\alpha$ is the wave vector,
   kept by every translation; $n$ is the wavefront number, the phase in whole turns, shifted by
   $t_u$ as $n\mapsto n+\alpha\cdot u$. Pairings of stack roots with places are invariant under joint translation.
4. **Conjugates (exact).** $L=-\langle v,\delta\rangle$, $f=-\langle v,\lambda\rangle$ with $\lambda=\alpha_{10}+\delta$ null, $\delta\cdot\lambda=-1$;
   the form holds them as the product $-2Lf$; the tenth mirror swaps them, $(x,L,f)\mapsto(x,f,L)$ (Lean
   CRY-035; rechecked). It carries the frame-one wave $(\alpha,0,1)$ to the place $(\alpha,1,0)$: it swaps a wave
   vector with a position. That is possible because E8 and $II_{9,1}$ are self-dual.
5. **At E12 (exact).** $s_{10}$ swaps $n_1\leftrightarrow n_2$ and fixes $n_3$. The link-2 light root $n_2+e$ pairs with
   link 1's stack root $\alpha-n\,n_1$ as $\alpha\cdot e+n$. So the light roots of any other link are the places of
   link 1's stack, at right angles to the 240 roots at frame $n=-\alpha\cdot e$ (all 240 $\alpha$, 80 $e$, $|n|\le3$).
   Each link is a straight for its own stack and the level for the others.
6. **The day on amounts (exact).** On amounts $F(\alpha,n)$ (frames mod 7) the day is the permutation
   $n\mapsto n+f(\alpha)$: a shift of the frame index. Its eigenvectors are the Fourier modes $\delta_{\alpha}\,z^{kn}$ with
   eigenvalue $z^{-kf(\alpha)}$: the frame number is shifted and its Fourier variable $k$ labels the invariant pieces.

| coordinate | adds in meetings | shifted by | conjugate partner (form) | verdict |
|---|---|---|---|---|
| E8 part $\alpha$ (stack) | yes | nothing ($t_u$, day keep it) | itself (E8 unimodular) | label: wave vector / charge |
| E8 part $x$ (places, $L=1$) | yes | $t_u$: $x\mapsto x+u$; day: $x\mapsto x+b$ | itself | position |
| frame $n$ or $f$ | yes | $t_u$: $+\alpha\cdot u$; day: $+\alpha\cdot b$ | level $L$ (product $-2Lf$; tenth mirror) | phase in whole turns = wavefront number: position-like (shifted), its Fourier variable is the momentum |
| level $L$ | yes | nothing (all 9 mirrors keep it) | frame $f$ | a charge of the web (the light-front $p^+$) |
| link coefficient $c_j$ (E12) | yes | each hop along link $j$: $\pm1$; day $D_j$: $+e\cdot b\,(+15)$ | in the form, $-\sum_{k\ne j}c_k$; in the walk, the angle $p_j$ | the walk's position along link $j$ (frame of stack $j$ is $-c_j$) |

### B. Light front and spectral flow (exact by hand; invariance checked symbolically)

Lean `WebMotion.day9_action`: $(x,L,f)\mapsto(x+L\,T,\;L,\;f+x\cdot T+15L)$, $T=T_{\rm day}=(1,0,0,3,0,2,0,1)$, $|T|^2=30$.
Textbook boost by $v$: $p_\perp\mapsto p_\perp+p^+v$, $p^+\mapsto p^+$, $p^-\mapsto p^-+p_\perp\cdot v+\tfrac12p^+|v|^2$. **The same map**
with $(p_\perp,p^+,p^-,v)=(x,L,f,T)$ and $\tfrac12|T|^2=15$. The invariant $2p^+p^- - |p_\perp|^2$ is
$-(x\cdot x-2Lf)=M^2$ of CRY-266, kept for every $v$ (sympy). Signs: all plus, no factor left over.

Spectral flow at level $k$ by $b$: weight $\mapsto$ weight $+kb$, $L_0\mapsto L_0+\text{weight}\cdot b+\tfrac k2|b|^2$, and
$J^\alpha_n\mapsto J^\alpha_{n+\alpha\cdot b}$. Term by term with CRY-552,
$T^{30}x = x-(x\cdot b)\delta+(x\cdot\delta)b-15(x\cdot\delta)\delta$: the level $k$ is $L=-x\cdot\delta$; $(x\cdot\delta)b$ is the weight
shift $kb$ (up to the sign of $b$); $-(x\cdot b)\delta$ is the mode shift $n\mapsto n+\alpha\cdot b$; $-15(x\cdot\delta)\delta$ is $\tfrac k2|b|^2$.
On E12 the thirty turns of the nine are $E(\delta_1,b)$ with $b=-T_{\rm day}=(-1,0,0,-3,0,-2,0,-1)$ (12×12
matrices, exact), and $D_j=s\,D_{j-1}s=E(\delta_j,b)$, same $b$; $D_1D_2\ne D_2D_1$.

**But:** a boost is an isometry, and an isometry acts on positions and on momenta alike. The match
says what the day is (a null rotation of $II_{9,1}$; a light-front boost, spectral flow), not which
side of the Fourier transform the lattice is on.

### C. Frames a day as charge (exact; names as in the Lean files, assumed)

- $f=-3Q+(\text{colour rung})+(\text{room rung})$ on all 240 (rechecked against Lean CRY-246).
- *New:* $b$ in named Cartan directions (exact on all 240, rank 8):
  $$f(\alpha) = -3T_{3L}-T_{3R}-3(B-L) - 2\langle\alpha,\alpha_1+\alpha_3\rangle - \tfrac32\langle\alpha,\alpha_7\rangle-2\langle\alpha,\alpha_8\rangle-\tfrac32\langle\alpha,-\theta\rangle$$
  $$\phantom{f(\alpha)} = -3Q + 2T_{3R} - \tfrac32(B-L) + (\text{colour: along the colour root } \alpha_1+\alpha_3) + (\text{copy: } A_3).$$
  $|b_{D_5}|^2 = 25$, $|b_{A_3}|^2=5$; the colour part is $-2(\alpha_1+\alpha_3)$, of square 8; the $-3Q$ part has square 12.
  The copy part is the mean of $f$ over each sixteen: $\pm\tfrac12,\pm\tfrac32$ (a ladder of step 1 across the four).
- Share of $\sum f^2=1800$: $-3Q$ 40 %, colour 27 %, the rest 33 %. 'Mostly charge' is a plurality, not a majority.
- The 28 at rest: components of 2, 6, 20 ($A_1+A_2+A_4$, Lean). **None is a gauge root** (P9): the six colour
  roots have $f=\pm2,\pm2,\pm4$, the two weak roots $f=\pm3$, the room's 20 roots $f\in\{\pm1,\dots,\pm4\}$, never 0.
  By name: the $A_1$ is $\pm(Q=0,\ Y=\pm\tfrac12,\ T_3=\mp\tfrac12,\ B-L=0)$, colourless (*new: the labels of a Higgs
  doublet's neutral member*); the $A_2$ is six colour-triplet roots with $T_3=0$, $Q=Y\in\{\pm\tfrac13,\pm\tfrac23\}$;
  the $A_4$ mixes lepton-like ($Q=0$, $Y=-\tfrac12$, $T_3=\tfrac12$, $B-L=-1$), charged ($Q=\pm1$) and quark-like roots.
  'Carriers' is wrong for them.
- 256 orders × 8 sixteens: $f$ exactly proportional to $Q$: 0; to $Y$: 0; to $B-L$: 0; to $T_{3L}$: 0 (P10).
  Closest: squared cosine $6/13\approx0.46$ with $Q$ and with $B-L$ (slope $-3$), $15/52$ with $Y$.
- On the sixteen at node 6 (out from the hub) $f$ runs over $-3..6$; for example $u$-type with $Q=\tfrac23$ takes $-3,-1,1$
  across the three colours: the colour part alone forbids any colour-blind charge.

### D. The Fourier test at E12 (exact)

(i) The frame number along link $j$ is a **coefficient**: $n=-c_j$ (since $\delta_j=-n_j$), which is the pairing
with the dual vector $-(n_j-w/3)\in M^*$, not with a lattice vector. The pairing with $n_j$ is $c_j-T=-\sum_{k\ne j}c_k$,
nought on the whole of stack $j$, so it cannot be a frame number; it is the level as seen from link $j$.
Coefficients and pairings are the two index positions of one vector (related by $G=1-J$, $\det -3$),
not a Fourier pair. The Fourier conjugate of $c_j$ is the angle $p_j\in\mathbb R/2\pi$: Lean
`WaveEquationOnLinks.phase_identity`, phase $=\sum_i p_i v_i$ with $v_i$ the link coordinates of a place and
$p_i=k\cdot s_i-\nu$; CRY-576, $P\cdot(n_j+e)=p_j+\xi\cdot e$.

(ii) Under $D_j$ on $n_k+e$ (all $4\times4\times240$): only $c_j$ moves, by $e\cdot b$ ($k=j$) or $e\cdot b+15$ ($k\ne j$); the
E8 part moves by $b$ iff $k\ne j$; $\langle v,n_j\rangle$ is kept, the other three pairings move by minus the change of $c_j$.
The day is **not thirty ticks of the walk**: (a) parity: each hop changes $T$ by $\pm1$, so thirty hops change it
by an even number, while $D_1$ moves a link-1 walker $e\cdot b$ links, odd for **112 of 240** kinds; (b) $D_1$ sends
**0 of 1440** off-link steps $\pm(n_k+e)$, $k\ne1$, to a step, and 116 of 480 on link 1 (56 of them fixed). So
'$f/30$ links a tick' is not a speed. The day is a linear isometry, a shear of coordinates (a change of light-front
frame): on amounts it is a shift of the frame index by $f(\alpha)$, and in Fourier variables the phase $z^{-kf(\alpha)}$.
Both descriptions are one statement.

(iii) **Verdict at E12: frame numbers are the walk's positions** ($-c_j$, a count of hops along link $j$); the walk's
momenta are the angles $p_j$ of $\cos\omega=\tfrac14\sum_j\cos p_j$ (with $\Theta(\xi)$ for the E8 part). The coordinator's
sentence must be turned round: what a frame holds is the wave in place form; its Fourier transform is momentum.

## Verdict

1. **What a frame number is.** E9: the coefficient of $\delta$, a whole count of steps along the straight;
   in the loop algebra the mode number of $e_\alpha\otimes t^n$ (textbook). E10: the wavefront number of the stack root
   as a wave on the places, $n=\alpha\cdot x$ at right angles: a phase in whole turns, shifted by translations,
   with the E8 part $\alpha$ as the kept wave vector. E12: minus the link coefficient $c_j$, the walk's place along
   link $j$, Fourier-conjugate to $p_j$.
2. **One day, a sentence a paper can state (exact):** *a day is the null rotation $E(\delta,b)$ of the lattice,
   the light-front boost with velocity $b$ ($\tfrac12|b|^2=15$), equivalently spectral flow by $b$ at level $L$; on the
   stack it shifts each root's frame by $\langle\alpha,b\rangle$, and it is a change of frame, not a motion of anything.*
   'Rendered' stays our picture.
3. **Shapes.** (1) frames add in meetings: exact, but every lattice coordinate adds, positions included:
   it does not decide. (2) $x\cdot x-2Lf$ as a mass shell: exact identity (Lean CRY-266), but the same expression is
   the interval of positions (CRY-041): true as a shape on either side. (3) The day as light-front boost and
   spectral flow: exact, term by term; it says what the day is, not where the lattice sits. (4) Sizes $28=2+6+20$
   and $f=-3Q+$rungs: exact (Lean); 'carriers': wrong (no gauge root and no room root is at rest; the $A_1$ has
   Higgs-doublet labels); 'mostly charge': 40 %; no order makes $f$ on a sixteen proportional to $Q$, $Y$, $B-L$;
   'charge as momentum along an extra direction': in the momentum reading the charges are the transverse
   momenta $x$, and $f$ is the light-front energy's Doppler shift $p_\perp\cdot b$ (CRY-285), not a charge.
4. **Corrected reading.** The lattice is the same on both sides of a Fourier transform only where it is
   self-dual: E8 and $II_{9,1}$ are, so at E9 and E10 a vector can be read as a place or as a charge, and the
   tenth mirror swaps the two roles; nothing chooses. E12 ($\det -3$) is not, and its dynamics decides: the walk
   is translation-invariant on $Q(E_{12})$, so the frame numbers along the four links are places, and momentum
   (including the mass angle $\xi$ inside E8, CRY-576) is their Fourier transform. In one sentence: *a frame
   number counts hops along a link (on the web: the wavefront a place sits on); what the frames hold is the
   wave in place form, and the four momenta are the angles conjugate to the four frame numbers.* The
   coordinator's 'charge as Kaluza-Klein momentum' and CRY-576's 'mass as momentum $\xi$ in E8' sit on opposite
   sides of the Fourier transform on E8's torus; they cannot both be momenta in one description.
5. **Next computation.** Put the walk's place amplitude on the four stacks and Fourier-transform it on one
   link: take the walk of CRY-576 restricted to states $e-n\,n_1$ and check that the frame-$n$ amplitudes of a
   packet with E8 momentum $\xi=2\pi\alpha/N$ (the classes of CRY-632) reproduce the wavefront reading of A3,
   that is whether the stack's discrete wave vectors $\alpha$ are the walk's special inner momenta.

## Slips

- The long search phrases returned nothing (the finder needs half the words to match); short pairs were used.
- The symbolic 'light-front equals day' line in `probe.py` writes both maps by hand after matching them, so it
  is a check of the invariant, not an independent derivation; the match itself is by hand (above).
- In `followup.py` a stray `c1` helper is defined and not used.

## Limits

- Places enumerated to norm 4 (2401) and frames to $|n|\le4$; the E12 pairing test samples 80 of 240 $e$.
- Names (colour, weak, $Q$, $Y$, $B-L$, the sixteen at node 6, copies by $A_3$ weight) are the Lean files' namings,
  assumed. 'Higgs-doublet labels' for the resting $A_1$ is a reading of labels only.
- The match to spectral flow is a match of formulas; no current algebra is built.
- Not Lean. No comparison with measurements.
