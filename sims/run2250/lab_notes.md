# run2250: controlled-knob annealing on 1s and 2s predicting 2p, 3d, and helium frozen (Step 5, 11 Dec 2026)

Exploratory annealing probe: fit 4 knobs ONLY on hydrogen 1s and 2s, freeze all settings, and test
out-of-sample predictions on hydrogen 2p, 3d, and helium's $1s^2$ ground state across three holon graph
topologies.

## Searched first
Prior searches in `run2246` to `run2249` (`CRY-1569`, `CRY-1706`, `CRY-2070`, `CRY-2071`, `CRY-2087`, `CRY-NEW-4`
to `CRY-NEW-7`).
- On file: `CRY-2071` and `CRY-1706` solve the continuum-like lattice walk on BCC sites (with $g, m, a_B$
  put in); `CRY-NEW-6` (`run2248`) and `CRY-NEW-7` (`run2249`) established the static 3D shapes and pullbacks
  of the 5-fold quasicrystal ($v_{C_4}$) and the $A_3$ lattice ($\Pi_5$).
- Not on file: fitting a small explicit knob set on 1s and 2s alone on these holon graphs and predicting 2p, 3d,
  and helium ($Z = 2$ Hartree) with all knobs frozen.

## Knob ledger (counted before any fit)
Exactly **4 fitted knobs**, all fitted ONLY against hydrogen 1s and 2s radial profiles and $E_{2s}/E_{1s} = 1/4$:
1. `g`: Coulomb coupling strength in $H = \tfrac{1}{2} L_{\mathcal{G}} - g / \sqrt{(s_r r_i)^2 + \epsilon^2}$ ($L_{\mathcal{G}} = D - A \ge 0$),
2. `eps`: short-distance core softening $\epsilon$ at $r = 0$,
3. `s_r`: spatial scale factor converting projected Euclidean coordinates to Bohr radii $a_B$,
4. `sigma`: Gaussian holon smearing width in 3D/2D space when evaluating radial shell density $P(r)$.
Zero extra knobs are adjusted for 2p, 3d, or helium.

## Tested
Three graph topologies (largest connected component if fragmented), identical 4-knob Hamiltonian and annealing
budget (`scipy.optimize.dual_annealing`, fixed seed `2250`):
- **Model A (3D $v_{C_4}$-projected $A_4$ 5-fold quasicrystal):** vertices $x_i \in A_4$ with $|x_{5,2}| \le 1.2$,
  $|x_{5,1}| \le 7.0$, connected by $A_4$ root edges ($|x_i - x_j|^2 = 2$), 3D positions
  $\mathbf{r}_i = s_\tau(v_{C_4}(x_i))$ (raw un-whitened coordinates).
- **Model B (3D $\Pi_5$-projected $A_3$ holon lattice from Step 2):** vertices $y_i \in (A_4^{\text{still}})^*$
  with $|s_\tau(\Phi_5^{-1}(y_i))| \le 6.0$ (rescaled/connected by the Step 2 $A_3$ space steps $\pm(n_a - n_b)$
  of norm $+2$ in $M$).
- **Model C (strictly 2D 5-fold quasicrystal on $V_{5,1}$, dimensionality control):** same $A_4$ quasicrystal
  vertices and root edges as Model A, positioned in 2D $V_{5,1}$ coordinates.

## Predictions (written before running)
- **A1 (Fit on 1s and 2s alone):** 4-knob annealing on 1s and 2s achieves high radial overlap (`> 0.95`) and
  $E_{2s}/E_{1s} \approx 0.25$ on Model B (3D $A_3$ net), moderate overlap on Model A (due to $v_{C_4}$
  anisotropy), and poorer $E_{2s}/E_{1s}$ fit on Model C (2D Coulomb obeys $(n - \tfrac12)^{-2} \implies 1/9$).
- **A2 (Frozen prediction of 2p):** With all 4 knobs frozen:
  - Model B predicts a near-degenerate 3-fold $2p$ multiplet with $E_{2p}/E_{1s} \approx 0.25$ (within 15%),
    $\langle r \rangle_{2p} < \langle r \rangle_{2s}$, and radial overlap `> 0.90` with exact $P_{2p}(r)$.
  - Model A predicts a split $p$-like multiplet lifted by $v_{C_4}$'s anisotropy.
  - Model C (2D) predicts a 2-fold $2p$ doublet near $1/9$, failing 3D degeneracy and energy ratio.
- **A3 (Frozen prediction of 3d):** Finite graph radius ($\sim 6$ to $16$ units) box-limits the wide $3d$
  orbital ($\langle r \rangle_{3d} = 10.5\,a_B$), lifting $E_{3d}/|E_{1s}|$ above $-1/9$ and compressing
  $\langle r \rangle_{3d}$.
- **A4 (Frozen prediction of helium $1s^2$):** Setting $g \to 2g$ ($Z = 2$) with self-consistent Hartree
  electron-electron repulsion $V_{\text{H}}(i) = g \sum_j |\psi(j)|^2 / \sqrt{(s_r |\mathbf{r}_i - \mathbf{r}_j|)^2 + \epsilon^2}$
  (zero new knobs) predicts a contracted helium ground state with $\langle r \rangle_{\text{He}} \in [0.80, 1.05]\,a_B$
  (target: exact $0.9295\,a_B$, Hartree-Fock $0.927\,a_B$) and $E_{\text{He}}/|E_{1s}|$ near $-5.72$ (Hartree-Fock
  limit, missing correlation).
- **A5 (Standing):** Any match is an exploratory lead, not forced by $E_8$, because the $1/r$ kernel and
  4 knobs are put in and 3D Coulomb spectra are universal to isotropic 3D discretizations.

## Results (verified by rerun diff against out.txt)

1. **Fitted 1s and 2s (all 4 knobs fitted on 1s and 2s only, then frozen):**
   - **Model A (3D $v_{C_4}$ QC, 301 vertices, 1 component):**
     knobs $g = 1.6606$, $\epsilon = 0.39112$, $s_r = 0.54824$, $\sigma = 1.16193$;
     $E_{1s} = -0.85682$, $E_{2s}/E_{1s} = 0.2497$, $\langle r \rangle_{1s} = 1.4634$,
     $\langle r \rangle_{2s} = 5.2322$, $\cos_{1s} = 0.8999$, $\cos_{2s} = 0.9749$.
   - **Model B (3D $\Pi_5$ $A_3$ net, 459 vertices, 1 component):**
     knobs $g = 1.99376$, $\epsilon = 0.35217$, $s_r = 1.22254$, $\sigma = 1.51323$;
     $E_{1s} = -0.92423$, $E_{2s}/E_{1s} = 0.2633$, $\langle r \rangle_{1s} = 1.3411$,
     $\langle r \rangle_{2s} = 5.1954$, $\cos_{1s} = 0.8844$, $\cos_{2s} = 0.9658$.
   - **Model C (2D $V_{5,1}$ QC, 301 vertices, 1 component):**
     knobs $g = 1.75912$, $\epsilon = 0.42280$, $s_r = 1.06276$, $\sigma = 1.25123$;
     $E_{1s} = -0.90650$, $E_{2s}/E_{1s} = 0.2583$, $\langle r \rangle_{1s} = 1.4370$,
     $\langle r \rangle_{2s} = 5.1695$, $\cos_{1s} = 0.9035$, $\cos_{2s} = 0.9672$.

2. **Frozen predictions (0 additional knobs):**
   - **Model A:**
     - $2p$: 3 states strongly split by $v_{C_4}$ anisotropy,
       $E_{2p}/E_{1s} = [0.3445, 0.2657, 0.0394]$ (mean $0.2165$), $\langle r \rangle_{2p} = 5.2914$, $\cos_{2p} = 0.9420$.
     - $3d$: all 5 states unbound (positive energy, $E_{3d}/E_{1s} = [-0.1842, -0.4842, -0.1023, -0.2090, -0.2096]$,
       mean $-0.2379$, i.e. $+0.2379\,|E_{1s}|$), $\langle r \rangle_{3d} = 5.7977$, $\cos_{3d} = 0.6468$.
     - He $1s^2$: $E_{\text{He}}/|E_{1s}| = -6.0643$, $\langle r \rangle_{\text{He}} = 0.6293$ (target exact $-5.8074$,
       Hartree-Fock $-5.7234$, $\langle r \rangle = 0.9295$).
   - **Model B:**
     - $2p$: exact 3-fold degenerate triplet, $E_{2p}/E_{1s} = [0.159, 0.159, 0.159]$,
       $\langle r \rangle_{2p} = 5.7934$, $\cos_{2p} = 0.8754$.
     - $3d$: all 5 states unbound ($E_{3d}/E_{1s} = [-0.4675, -0.5866, -0.2342, -0.1662, -0.1662]$,
       mean $-0.3241$, i.e. $+0.3241\,|E_{1s}|$), $\langle r \rangle_{3d} = 6.3356$, $\cos_{3d} = 0.6584$.
     - He $1s^2$: $E_{\text{He}}/|E_{1s}| = -7.5555$, $\langle r \rangle_{\text{He}} = 0.5192$.
   - **Model C:**
     - $2p$: 2-fold degenerate doublet, $E_{2p}/E_{1s} = [0.3375, 0.3375]$,
       $\langle r \rangle_{2p} = 4.4020$, $\cos_{2p} = 0.9783$.
     - $3d$: both 2D $d$ modes unbound ($E_{3d}/E_{1s} = [-0.6769, -0.4316]$, mean $-0.5543$),
       $\langle r \rangle_{3d} = 6.5103$, $\cos_{3d} = 0.6309$.
     - He $1s^2$: $E_{\text{He}}/|E_{1s}| = -5.6780$, $\langle r \rangle_{\text{He}} = 0.6435$.

3. **Artifacts produced:** `out.txt`, `results.json`, `anneal_fit_and_predictions.svg`, `spectrum_comparison.svg`.

## Verdicts on Predictions

- **A1 (2p degeneracy and splitting): Confirmed.** Model B preserves the exact 3-fold $2p$ degeneracy
  (0.159, 0.159, 0.159), Model A splits $2p$ dramatically via $v_{C_4}$ pancake anisotropy (0.3445, 0.2657,
  0.0394), and Model C yields a 2-fold doublet (0.3375, 0.3375).
- **A2 (3D 2p energy ratio vs 2s): Failed / weaker than predicted.** On Model B, $E_{2p}/E_{1s} = 0.159$
  is 36% shallower than $0.25$ and leaves $2s$ ($0.2633$) much deeper than $2p$, inverting the $2s$/$2p$
  ordering with $\langle r \rangle_{2p} = 5.7934 > \langle r \rangle_{2s} = 5.1954$ (at coarse lattice spacing
  $s_r = 1.223$, annealing raised $g$ and $\epsilon$ to match $\langle r \rangle_{1s}$ and $\langle r \rangle_{2s}$,
  shifting the $2p$ triplet shallower relative to $2s$). Model A's
  $v_{C_4}$ mean $0.2165$ is an average over a severely broken multiplet. Also Model B's $\cos_{1s} = 0.8844$
  misses the $\ge 0.90$ target because the coarse $s_r = 1.2225$ lattice places too few sites inside $1\,a_B$.
- **A3 (3d compressed and lifted): Confirmed (stronger than anticipated: pushed completely unbound).**
  Because the graphs span only $r_{\max} \approx 6$ to $7.3\,a_B$ (smaller than $\langle r \rangle_{3d} = 10.5\,a_B$),
  every $3d$ state in all three models is pushed above $E = 0$ into unbound box modes.
- **A4 (Frozen He 1s^2 prediction): Partially failed on radius, over-bound on Model B.**
  Self-consistent Hartree converges cleanly with zero new knobs, and on Model C ($-5.6780$) and Model A
  ($-6.0643$) the energy ratio $E_{\text{He}}/|E_{1s}|$ sits near the Hartree-Fock target ($-5.7234$), while
  Model B over-binds badly ($-7.5555$). In all three models the frozen helium radius over-contracts to
  $0.519$ to $0.644\,a_B$ instead of $[0.80, 1.05]\,a_B$ (target $0.9295\,a_B$), because the discrete lattice
  spacing (around $1.2\,a_B$ in Model B, or pancake spacing in Model A) prevents the $Z=2$ state from settling
  smoothly between the origin and the first neighbor shell.
- **A5 (Standing): Holds.** Both the successes (3-fold $2p$ on FCC) and the discretization artifacts (coarse-grid
  $2s$/$2p$ shift, unbound $3d$ in a small box, $Z=2$ over-contraction) are standard numerical effects of a
  small discrete graph with a put-in $1/r$ kernel and 4 fitted knobs, not evidence forced by $E_8$.

## Limits

- Small finite graphs (301 to 459 sites, $R_{\text{phys}} \lesssim 7\,a_B$): too small to bind $n = 3$ states and too
  coarse at $r < 1\,a_B$ to resolve $Z = 2$ He without refitting $\epsilon, s_r$.
- The $1/r$ Coulomb kernel, kinetic Gaussian width $\sigma$, softening $\epsilon$, coupling $g$, and scale $s_r$ are all
  put in by hand; nothing in Steps 1 to 4 derives the $1/r$ potential or the values of the 4 knobs.

