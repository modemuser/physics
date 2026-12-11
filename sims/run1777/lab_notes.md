# Run 1777: is the gauge coupling induced? 1/alpha = 0 at the lattice

The number is the
strength of the gauge force at the top. The coordinator's guess (a guide, not a result): it is
not a number. A gauge field in the framework is a turn on each link (CRY-814) with no rule of
its own, i.e. no kinetic term: an INDUCED gauge field, $1/g^2(\Lambda) = 0$ at the lattice
scale, and all of $1/\alpha$ at low energy comes from the charged content between $\Lambda$ and
the measurement.

## Searched first

- `registry.py find induced gauge`, `compositeness`, `kinetic term gauge`, `one-loop beta`: no
  record. `find Landau pole`: CRY-152 (the fine-structure constant, open summit), CRY-506
  (archived target). `find Sakharov`: only baryogenesis (CRY-138, CRY-494), not induced gravity
  or induced gauge fields. `find running coupling`: MAT-109 only (old map).
- `seen.py induced gauge`, `seen.py coupling unification Landau`, `seen.py Sakharov`,
  `seen.py running coupling`: `Reached/DarkEnergyHiggsGenerationsAndQuantumDarwinism.lean`
  line 74 has a UV Landau pole `invAlphaRG = 0` as a top-down template (not on the tower's
  content); `notes/named-gaps-2026-11-28.md` and `notes/physics-coverage-2026-11-26.md`: running
  couplings not on the map. `seen.py beta coefficient`: `Physics/Particles/WeinbergAngle.lean`
  (b_i for N_gen 16s, n_H, k_10; E8 root-summed betas), CRY-437 (put-in).
  `find fourth generation`: CRY-229 (a fourth generation must be heavy), CRY-250.
  `find vector-like`: CRY-633, CRY-641, CRY-832.
- Conclusion: the induced-coupling (compositeness) condition has NOT been tried on the map
  before. Last night's B1 and B2 (notes/batch3/RunningFromThreeEighths.md, TheTopCoupling.md)
  ran the standard unification with a free $\alpha_U$; B2 found no number in the framework is a
  coupling and that the measured values need $\alpha_U^{-1} \approx 38.6$ to $41.5$.
- Read: B1 run.py (its one- and two-loop beta code passes SM and 2HDM asserts: reused for the
  two-loop estimate after checking), its census table, B2; CRY-213, 216, 231, 582, 590, 604,
  624, 814, 832.
- What the records give, before computing:
  - CRY-213: 248 = 99 multiplets: carriers (8 roots + 4 wires), 8 copies of the 16 (128 roots),
    and 48 further: leptoquark-type $(3,2)_{-5/6}$ + conj (12 roots), slab 5 = $10+\overline{10}$
    of SU(5) (20 roots), 12 Higgs-shaped doublets (24 roots), 12 colour triplets (36 roots), 16
    singlets (12 roots + 4 wires). In SO(10) x SU(4) words: (45,1) = SM carriers + X/Y
    (leptoquarks) + $10+\overline{10}$ + 1; (1,15) = 15 singlets; (10,6) = doublets + triplets
    (60 roots); (16,4)+(16bar,4bar) = the 128. So the "48 further" are exactly the non-standard
    vectors of SO(10) x SU(4) (LQ, slab 5, 16 singlets) and the (10,6).
  - CRY-832 (and we, 2 Dec): a χ is a root WITH its opposite, one walker per pair {e, -e}; the
    opposite root is the antiparticle. So the 128 are FOUR chiral 16s, and the same rule must
    hold for every set of roots: one Weyl walker per pair (call it the PAIR RULE). On a real set
    R+R̄ that is $\Delta b = \frac13 T_{\rm all}$ for a fermion (half of a Majorana fermion in the
    real set), $\frac16 T_{\rm all}$ for a complex scalar, $-\frac{11}{3} T_{\rm all}$ for a
    vector, with $T_{\rm all}$ summed over all roots of the set. The opposite counting (every
    root its own Weyl field; the 8-copies reading CRY-832 rules out) doubles fermions and
    scalars: called DOUBLE here, only for comparison.
  - CRY-814: the turns $\theta_l$ are free inputs; CRY-590: no rule makes circulations
    propagate. No kinetic term: this is the induced setting.
  - CRY-582, CRY-604: the step is $\ge 1.1435$ Planck lengths (a bound), so
    $\Lambda \le M_{\rm Pl}/1.1435$. Taken $\Lambda_0 = M_{\rm Pl}/1.14$,
    $M_{\rm Pl} = 1.2209\times10^{19}$ GeV (from memory), and as a parameter.

## Tested

A. The content, built independently from E8's roots in the orthonormal basis
($\pm e_i \pm e_j$, $(\pm\frac12)^8$ even), SO(10) on coordinates 1 to 5 and SU(4) = SO(6) on
6 to 8, colour on 1 to 3, weak on 4, 5; $Y = -\frac13(w_1+w_2+w_3) + \frac12(w_4+w_5)$. Count
248; $T_{\rm all}$ of each set; the coefficients for each spin; $b_{\rm EM} = \frac53 b_1 + b_2$.

B. Induced at $\Lambda$, each SM coupling separately:
$$\alpha_i^{-1}(M_Z) = \frac{1}{2\pi}\Big[b_i^{\rm SM} L_Z + \tfrac43 L_4 + \Delta b_i^{X} L_X\Big],\quad L_k = \ln\frac{\Lambda}{M_k},$$
(i) all light (maximum), (ii) SM only (minimum), (iii) $M_4$ and $M_X$: two differences fix
$L_X$ (and, with $\Lambda$ free, $\Lambda$), the sum fixes $L_4$. Two loop rules: GAUGE (the
standard one-loop effective theory below $\Lambda$, the gauge field's own loops included once
it propagates) and MATTER-ONLY (Sakharov's leading order: only charged matter induces the
kinetic term). Spins: leptoquarks V/F/S, slab 5 V/F/S, (10,6) F/S; counting PAIR/DOUBLE. A
special variant the framework singles out with no choice of spin: every root pair a walker
(Weyl), the gauge field the link turns (CRY-814) of the SM group.

C. Induced unified coupling: $\alpha_U^{-1}(M_U) = \frac{b_G}{2\pi}\ln\frac{\Lambda}{M_U}$ with
$G$ = E8, SO(10) x SU(4), SU(5); needed $b_G \approx 2\pi\cdot 40/\ln(\Lambda/M_U)$.

D. Error: cutoff ambiguity $\Lambda \to c\Lambda$, $c \in [1/2\pi, 2\pi]$; two loops from B1's
formulas (Landau scale shift when running the measured values upward).

## Predicted (before computing)

P1. 248 states; $T_{\rm all}$ over the 240 roots $= (30,30,30)$ (B1).
P2. With the PAIR rule and gauge loops, the most that all non-carrier roots as Weyl fermions
can give is $b = (0,-\frac{22}{3},-11) + \frac13(30,28,27) = (10, 2, -2)$. So SU(3) is
asymptotically free whatever the masses: it CANNOT be induced. SU(2): $b_2 \le 2$, so
$\alpha_2^{-1}(M_Z) \le 2\cdot 39.3/2\pi \approx 12.5$ against the measured 29.6: cannot be
induced either. U(1)$_Y$: $\alpha_1^{-1}(M_Z) \le 10\cdot 39.3/2\pi \approx 62.6$ against 59.0:
just possible. Prediction: the guess FAILS for colour and weak and survives only for
hypercharge, under the framework's own counting.
P3. The coordinator's back-of-envelope omits the W loop. With the W ($-\frac{22}{3}$ in
$b_{\rm EM}$) the SM gives $b_{\rm EM} = \frac{11}{3}$ and $\alpha_{\rm EM}^{-1}(M_Z) \approx 23$, not
67. Also the (10,6) "as much as three generations again" holds only under DOUBLE counting
($\sum Q^2$ over 60 Weyl = 16); under the pair rule it is half (8).
P4. MATTER-ONLY with PAIR: $b \le \frac13(30,28,27) = (10, 9.33, 9)$; $\alpha^{-1} \le
(62.6, 58.4, 56.3)$: all three inducible in size. Whether one $(M_4, M_X)$ meets all three:
expect not with one common $M_X$ (two differences, one unknown), but with $\Lambda$ free a
point exists; I guess its $\Lambda$ will not sit at $M_{\rm Pl}/1.14$.
P5. Every candidate unified group with gauge loops is asymptotically free with the framework's
content (E8: $b = -110$), so "induced unified coupling" fails with gauge loops; matter only,
SU(5) gets $b_5 \sim 8$ to 17, not the needed $\sim 27$.
P6. Verdict expected: (a) excluded for SU(3) and SU(2) in the standard (gauge-loop) reading;
(c)-like or a narrow (b) in the matter-only reading.

## Results

Scripts: `run.py` (A to D; exact Fractions for content and $b$, mpmath dps 30 for logs, numpy
for the box scans) -> `results.txt`, `results.json`; `window.py` -> `window.txt/json` (the
$\Lambda$ window, 4 thresholds, positivity on the path); `walkers_per_chi.py` (superseded, see
slips); `walkers_mirrors.py` -> `walkers_mirrors.txt/json` (N walkers per χ with the extra
copies given their own mass). Measured inputs (from memory): $\alpha_{\rm EM}^{-1}(M_Z) = 127.95$,
$\sin^2\theta_W = 0.23122$, $\alpha_s = 0.1180$, $M_{\rm Pl} = 1.2209\times10^{19}$ GeV; so
$(\alpha_1^{-1},\alpha_2^{-1},\alpha_3^{-1})(M_Z) = (59.02, 29.58, 8.475)$, $\Lambda_0 = 10^{19.03}$ GeV,
$L_Z = \ln(\Lambda_0/M_Z) = 39.30$.

### A. The content (exact)

Built from the 240 roots in the orthonormal basis; P1 held: 248 states, $T_{\rm all} = (30,30,30)$.

| set (CRY-213 name) | SO(10)xSU(4) | roots | SM content | $T_{\rm all}=(T_1,T_2,T_3)$ | $\sum Q^2$ |
|---|---|---:|---|---|---:|
| carriers | (45,1) | 8 (+4 wires) | $(8,1)_0+(1,3)_0+(1,1)_0$ | (0, 2, 3) | 2 |
| leptoquark (slab 4) | (45,1) | 12 | $(3,2)_{-5/6}$ + conj | (5, 3, 2) | 34/3 |
| slab 5 | (45,1) | 20 | $10+\overline{10}$ of SU(5) | (3, 3, 3) | 8 |
| Higgs-shaped doublets | (10,6) | 24 | $6\times[(1,2)_{1/2}+(1,2)_{-1/2}]$ | (18/5, 6, 0) | 12 |
| colour triplets | (10,6) | 36 | $6\times[(3,1)_{-1/3}+(\bar3,1)_{1/3}]$ | (12/5, 0, 6) | 4 |
| singlets | (1,15) + 1 of (45,1) | 12 (+4 wires) | $16\times(1,1)_0$ | 0 | 0 |
| four copies + opposites | (16,4)+(16bar,4bar) | 128 | $4\times16$ (CRY-832) | (16,16,16) | 128/3 |

So the "48 further multiplets" are exactly: the non-standard vectors of SO(10) x SU(4) (the 12
leptoquark roots and the 20 of slab 5 inside the 45; the 15 of SU(4) and one more U(1), all SM
singlets) and the (10,6) (60 roots). Each of the four copies has $T=(2,2,2)$ exactly.

One-loop coefficient per set, $\Delta b_i = c_s\,T_{{\rm all},i}$ (exact):

| spin | PAIR rule (CRY-832: one walker per {e,-e}) | DOUBLE (each root its own field) |
|---|---|---|
| vector | $-\frac{11}{3}$ | $-\frac{11}{3}$ |
| Weyl fermion | $+\frac13$ | $+\frac23$ |
| complex scalar | $+\frac16$ | $+\frac13$ |

E.g. one copy of the 16 (pair): $\frac13\cdot4 = \frac43$ in each $b_i$; the (10,6) as fermions:
$(2,2,2)$ pair, $(4,4,4)$ double; as scalars $(1,1,1)$ (pair). Check: carriers as vectors +
three copies + one Higgs doublet give $(\frac{41}{10},-\frac{19}{6},-7)$ (asserted).

### The coordinator's back-of-envelope (P3)

Exact: three generations of Weyl fermions give $\sum Q^2 = 16$, $b_{\rm EM}^{\rm ferm} = \frac{32}{3}$,
$1.698$ per e-fold; from $M_{\rm Pl}$ ($\ln = 39.44$) to $M_Z$: 66.9; four copies 89.3. These
numbers are right, but the test is wrong in three ways (P3 held):
1. it leaves out the W loop: the SM's full $b_{\rm EM} = \frac53 b_1 + b_2 = \frac{11}{3}$ (W:
   $-\frac{22}{3}$, Higgs $+\frac13$), so the induced SM value is $\alpha_{\rm EM}^{-1}(M_Z) = 23.0$, not 67;
2. above $M_Z$ electromagnetism is not a gauge coupling of its own: it is $\frac53\alpha_1^{-1} + \alpha_2^{-1}$,
   and the guess has to hold for SU(2) and SU(3) separately, which is where it fails (below);
3. the (10,6) as "three generations again" ($\sum Q^2 = 16$ over 60 roots) holds only for DOUBLE
   counting; with the pair rule it is half ($b_{\rm EM} = \frac{16}{3}$).

### B. Induced at $\Lambda$: each SM coupling separately

$$\alpha_i^{-1}(M_Z) = \frac{1}{2\pi}\Big[b_i^{\rm SM}L_Z + \Delta b_i^{(4)}L_4 + \Delta b_i^{X}L_X + \Delta b_i^{D}L_D + \Delta b_i^{T}L_T\Big],\qquad L_k=\ln\frac{\Lambda}{M_k}\in[0,L_Z],$$
with $\alpha_i^{-1}(\mu) > 0$ required at every $\mu$ between $M_Z$ and $\Lambda$ (no pole in between).

**The framework's own counting (PAIR, N = 1), gauge loops: EXCLUDED for colour and weak (exact).**
With every non-carrier root pair a Weyl walker (the most charged content E8 holds),
$$b^{\rm top} = \big(0,-\tfrac{22}{3},-11\big) + \tfrac13(30,28,27) = (10,\,2,\,-2)\quad(+\text{Higgs }(\tfrac1{10},\tfrac16,0)),$$
and with the carriers' roots also walkers (link turns as the only gauge field, CRY-814)
$(10.1, \frac{17}{6}, -1)$. So $b_3 < 0$ for every spin choice and every mass: SU(3) is
asymptotically free with all of E8's content; $\alpha_3^{-1}$ cannot be 0 at $\Lambda$ and positive
below. SU(2): $b_2 \le \frac{17}{6}$, so $\alpha_2^{-1}(M_Z) \le \frac{17}{6}\frac{39.30}{2\pi} = 17.7$
against 29.58 (at $\Lambda_0$; $\Lambda$ is bounded above by CRY-604, so a larger $\Lambda$ is not
available). Hypercharge: $\alpha_1^{-1}(M_Z) \le 63.2$ (all light) against 59.02: inducible,
on a line; for leptoquark, slab 5 and (10,6) as fermions at one mass $M_X$:
$$\tfrac43 L_4 + \tfrac{14}{3}L_X = 2\pi(59.02) - \tfrac{41}{10}L_Z = 209.7,$$
i.e. $M_X \lesssim 10$ to 25 TeV with $M_4$ between 1 TeV and $M_X$ (numeric). All light, pair, all
fermions: $(\alpha_1^{-1},\alpha_2^{-1},\alpha_3^{-1}) = (63.2, 13.6, -12.5)$; SM only: $(25.6, -19.8, -43.8)$.
(Their $\frac53\alpha_1^{-1}+\alpha_2^{-1} = 118.9$ all light: near 128, but meaningless while $\alpha_3^{-1}<0$
and $\alpha_2^{-1}$ is 16 short.)

**PAIR, matter only (Sakharov's leading order): EXCLUDED, for the opposite reason.** Then every
$b_i>0$ and colour comes out too WEAK: three generations of quarks alone give
$\alpha_3^{-1}(M_Z) \ge \frac{4 L_Z}{2\pi} = 25.0$ against 8.475. Lowering $\Lambda$ to fix colour needs
$L_Z \le 2\pi(8.475)/4 = 13.3$ ($\Lambda \lesssim 5\times10^7$ GeV), where hypercharge reaches at most
$10.1\cdot13.3/2\pi = 21 < 59$. Excluded for every mass and every $\Lambda$ (exact inequalities).

Scans (numeric): 72 spin/count/loop variants (+4 'every root a walker'): best largest miss over
the three, $\Lambda_0$ fixed, 4 thresholds: PAIR gauge 20.99, PAIR matter 20.2 (in units of
$\alpha^{-1}$). Exact solution lines with 4 thresholds at $\Lambda_0$: 1 of 72 inside the box
(double, gauge, LQ vectors), and it fails positivity ($b^{\rm top} = (-1.47,-1.33,-1.67)$: a pole
between $10^{13.7}$ GeV and $\Lambda$). With $\Lambda$ scanned from $10^4$ GeV to $\Lambda_0$ (step
0.02 decade), positivity enforced, $M_4 \ge 1$ TeV, all masses $\ge 100$ GeV: PAIR 0 of 36
variants anywhere.

**N walkers per χ (the one integer that would change this).** Scaling fermions and scalars by N,
with the extra $(N-1)\times3$ copies given their own mass $M_{\rm mir} \ge 1$ TeV
(`walkers_mirrors.py`):

| N | spin variants with a solution (of 18) | $\Lambda$ window (log10 GeV) | what is pinned |
|---|---|---|---|
| 1 | 0 | none | excluded |
| 2 | 5 (isolated points) | 12.0 to 13.6 | everything near the edge: $M_{\rm mir}\approx M_4 \approx 1$ to 2.5 TeV, $M_D \approx 150$ to 400 GeV |
| 3 | 14 | up to 19.0 (Planck) only with leptoquarks as vectors; else $\le 13.7$ | $M_X = 10^{13.7}$ GeV |
| 4 | 16 | same | $M_X = 10^{13.7}$ |
| 5 | 18 | same | $M_X = 10^{13.7}$ |

What the solutions say: whenever a solution exists, the leptoquark scale is pinned at
$M_X \approx 10^{13.7}$ GeV (exactly B1's one-threshold unification scale T28, $10^{13.706}$) and the
(10,6) doublets must sit low; the universal pieces (fourth copy, extra copies) float over
many decades. The reason, by hand: above $M_X$ the content is complete SU(5) multiplets, so all
three $\alpha_i^{-1}$ are equal at $M_X$: the induced condition reproduces ordinary SU(5)
unification at $M_X$, and the universal heavy masses take the place of the free $\alpha_U$. They
are not predicted: (c).

### C. An induced unified coupling

Needed: $b_G = 2\pi\alpha_U^{-1}/\ln(\Lambda_0/M_U)$ = 26.98 (C01, $M_U=10^{14.83}$), 21.01 (C15),
19.79 (T28). With gauge loops every candidate is asymptotically free (exact): E8 all gauge
$b = -110$; E8 turns + every root pair a walker $-100$ (pair) / $-90$ (double); SO(10) $-22$ or $-23$;
SU(4) $-6$ or $-\frac{23}{3}$; SU(5) $-10$ to $-\frac{23}{2}$ (pair). So $1/\alpha_G(\Lambda)=0$ is impossible
for any unified group with this content (P5 held). Matter only, pair: $b_G = \frac{19}{3}$ to 10,
$\alpha_U^{-1}(M_U) = 9.7$ to 19.5 against 38.6 to 41.5: too strong. Matter only, double: 
$b_G = \frac{38}{3}$ to 20; the closest is E8 turns + every root a walker, $b=20$: 39.02 against T28's
38.61 (+1.1%) and 37.32 against C15's 39.20 (-4.8%). 2 of 108 comparisons within 5%, both in one
reading that B excludes twice (double counting is what CRY-832 rules out; matter-only cannot give
colour), against a target (T28) that was itself tuned: by chance about 1 to 2 such hits are
expected among the ~54 positive values. A guide, not a lead.

### D. Errors

Cutoff ambiguity $\Lambda \to c\Lambda$: $\delta\alpha_i^{-1} = b_i\ln c/2\pi$ = $\pm0.11\,b$ ($c=2$),
$\pm0.18\,b$ ($c=\pi$), $\pm0.29\,b$ ($c=2\pi$): 1 to 3 units for $b\approx10$. Two loops (B1's formulas,
SM and 2HDM asserts pass): running the measured values up with all pair/fermion content light, the
hypercharge pole moves from $10^{17.91}$ to $10^{17.48}$ GeV (about 1.6 units of $\alpha_1^{-1}$ at fixed
$\Lambda$). Near $\Lambda$ the coupling is strong and the one-loop log is only leading-log; still, the
misses under the pair rule are a wrong sign (SU(3)) and 12 to 16 units (SU(2)), far outside.

## Verdict

(a) EXCLUDED with the framework's own content and counting. With one walker for each χ (a root
with its opposite; CRY-832, our 2 Dec reading), all of E8 between $M_Z$ and the lattice is not
enough charged matter: colour stays asymptotically free ($b_3 \le -1$, exact) so its coupling cannot
be infinite at the lattice; the weak coupling would come out at most 17.7 against 29.6. If the gauge
field's own loops are dropped (matter-only induction) colour comes out too weak instead
($\alpha_3^{-1}\ge 25$ against 8.5). This holds for every spin assignment of the 48 further
multiplets, every mass, and every $\Lambda$ up to the bound $M_{\rm Pl}/1.14$. Only hypercharge can be
induced, on a line in $(M_4, M_X)$.
If there were $N\ge3$ walkers per χ (or $N=2$ marginally), the condition can be met, but it is
(c), empty: it reduces to SU(5) unification at $M_X = 10^{13.7}$ GeV (below the proton-decay limits
for vector leptoquarks, from memory $\gtrsim10^{15.5}$) with the fourth copy's mass free over many
decades; it does not fix $M_4$.
The single further fact that would make it predictive: the masses of the universal heavy content
(the fourth copy and any extra walkers), e.g. a rule that they sit at the lattice scale or at one
named scale; with $N=1$ no fact inside E8 rescues colour, even with everything light it needs $\Delta b_3 \approx +2.4$ to $+3.4$
more coloured content (seven to ten more Weyl triplets than E8 holds; needed $b_3 = 2\pi\cdot8.475/39.30 = 1.36$)
and $\Delta b_2 \approx +1.9$ to $+2.6$ (needed $b_2 = 4.73$).

Count of choices tried (look-elsewhere): B: 76 content/rule variants (2 countings x 2 loop rules x
18 spin assignments + 4 'every root a walker'), each at all-light, SM-only, 2 thresholds with
$\Lambda$ fixed and free, 4 thresholds at $\Lambda_0$, 4 thresholds over 752 values of $\Lambda$; N = 1 to 5
x 18 spins with mirrors (90). C: 36 groups x 3 targets = 108. No choice is singled out by the
framework except the pair rule, and that one is excluded.

## Slips

1. First box solution (double, gauge, LQ vectors, 4 thresholds, $\Lambda_0$) looked like a hit; it
   had a pole between $10^{13.7}$ GeV and $\Lambda$ (negative $b$ above $M_X$). Positivity on the whole
   path was added; the hit is gone.
2. `walkers_per_chi.py` put $3N$ generations at $M_Z$ (all copies light); for $N\ge2$ that is six or
   more light generations. Superseded by `walkers_mirrors.py`, which gives the extra copies their
   own mass; the N = 2 window shrinks from 6 variants with wide ranges to 5 isolated points. The
   first file is kept, not used.
3. In the N-scan the put-in Higgs doublet (when the (10,6) are fermions) was scaled by N in one
   script: a shift of at most $N/10$ in $b_1$, $N/6$ in $b_2$; immaterial to the verdict.
4. The coordinator's back-of-envelope (wrong as a test, see P3), and my P4 (matter-only "all three
   inducible in size"): FAILED: colour is too weak in matter-only, its minimum is above the value.
   P2, P3, P5 held. P6 held for the pair rule.
5. Label slip in `results.txt` B'' rows: the keys 'L4', 'LX', ... hold log10 masses, not logs.

## Limits

- One loop with sharp thresholds; the induced condition is applied as $\alpha^{-1}(\Lambda)=0$ in the
  leading log; finite parts near a strong-coupling cutoff are O(1) per unit $b$ (section D).
- Spins of the 48 further multiplets are not fixed by the records: all assignments tried.
  Massive vectors counted as $-\frac{11}{3}T$ (no Goldstone correction).
- Anomalies of the chiral pair-rule choice for the real sets (which half of the (10,6) is the
  particle) not checked; $b$ does not depend on that choice.
- $\Lambda$ bound from CRY-604 is a bound, not a value; $M_{\rm Pl}$, the measured couplings and the
  proton-decay limit are from memory.
- Nothing here is in Lean; exact statements are the coefficients and the sign inequalities.
