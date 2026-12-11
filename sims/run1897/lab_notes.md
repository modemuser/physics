# Run 1897: time turned around the Mercator chart, temperature measured in a probe (batch 20, 'pulling the coil')

**new:** relative to CRY-1281 to CRY-1290 (batch 19: T3 the shift phi -> phi + i pi as identities; T4 the thermal result for the local generator, one fit, one size) and CRY-1205/1279/run 1896: the observer's two-point function along its own clock continued to complex time $t=r e^{-i\lambda_t}$; a KMS-shift fit $\beta$ and a detector ratio, each with a control (same eigenvalues and weights, exactly thermal occupations); both generators x both states x one-/two-sided x 400/600/800 places x three distances; a size scan; the walk's own $W=i\log U_e$ matrix elements against distance; the whole-count Floquet version.
**reproduced:** T4 / N19-09 (two-sided flat-chart vacuum with the local generator is roughly thermal near $\kappa/2\pi$; static vacuum is cold; one-sided chart vacuum is not thermal), at +7 to +16 per cent here (batch 19: +5.2 per cent, 3-mode occupation fit, unbounded $N=\kappa y$, one size).

(Worker run, 5 Dec. Folder checked free. Nothing outside it touched; no lake, git, registry. Everything is computed on a finite chain; no comparison with measurements. Searched: only the files listed in the brief; I did not run registry.py/seen.py as the brief forbade touching registry/notes.)

## Set-up
Places $y_j$ (half-integers), clock $N(y)=\tanh(\kappa y)$ (odd; $\approx\kappa y$ near the middle, $\to\pm1$ far), $\kappa=0.1$ (also 0.05, 0.2 at 800), mass angle $m=0.002$. $T_0=\kappa/2\pi$, $\beta_0=1/T_0$. Two-sided: $L$ places on $[-L/2,L/2]$; one-sided: the right $L/2$ places with a wall at the middle. Observers at $y_0=2.5,5.5,10.5$.
- (L) local generator: $W_{loc}=\sin k\,\sigma_z-m\sigma_x$ (nearest neighbour, open chain), $H=\tfrac12\{N,W_{loc}\}$.
- (W) the walk's own: $W=i\log U_e$ (circulant on the chain, run 1889), $H=\tfrac12\{N,W\}$.
- (WC) whole count: $B=30$ ticks; place $y$ applies $U_e$ on $n(y)=\mathrm{round}(|N|B)$ of the 30 ticks (Bresenham pattern, same phase at all places); at an inactive place the amplitude stays; maximal runs of active places are walked with reflection at the run ends (the unitary way to leave inactive places alone); the mirror side applies $U_e^\dagger$. Floquet $F=\prod_\tau U_\tau$, quasi-energy $E=-\arg\lambda/B$ (folded to $\pm\pi/B=\pm0.105$; also an 'unfolded' version choosing the branch nearest $\langle\{N,W\}/2\rangle$). This is ONE realisation of 'whole counts'.
- States: chart = filled lower band of the uniform step (N=1) on the whole chain (two-sided) or on the half (one-sided); static = filled negative band of $H$.
- Probe: $G^>(t)=\langle c(t)c^\dagger\rangle=\mathrm{Tr}_{site}[e^{-iHt}(1-\Pi)]$, $G^<(t)=\mathrm{Tr}_{site}[e^{-iHt}\Pi]$, restricted to a low-energy window $|E|\le6T_0$ (complex-time growth $e^{|E|r}$ makes the full band unusable: stated limit). KMS: $G^>(t)=G^<(t+i\beta)$; at $t=-i\tau$, $G^>(-i\tau)=G^<(-i(\tau-\beta))$ ratio $+1$ = time-ordered function antiperiodic. $\beta$ fitted on $\tau\in(0.2,0.8)\beta_0$. Detector: ratio $\hat g^<(E)/\hat g^>(E)$ with Gaussian switching of energy width $T_0/2$, slope of $\ln$ ratio over $E\in[-3T_0,3T_0]$ equals $-\beta$ if thermal (detailed balance, known). Controls give the estimator's own bias.
Words: turning angle $\lambda_t$ (complex time), not the hinge's half angle $\lambda$; $\phi$, $\theta$ not used.

## Predictions (written before running)
P1 chart + (L) thermal at $T_0$, error falls with size; static not. P2 antiperiodic, period $2\pi/\kappa$, no factor 2. P3 (W) fails (log non-local). P4 whole count local, thermal unknown. Mine: P5 smaller $\kappa$ is worse (levels spacing $\pi/400=0.0079$ vs $T_0=0.008$ at $\kappa=0.05$); P6 thermal only for $\kappa y_0\ll1$ (N saturates, the far region is flat vacuum); P7 the whole-count gating reflects at every inactive place and slows bodies below $N$.

## Results ($T_{KMS}/T_0$, residual of the $\beta_0$ shift relation in brackets; 'det' = detector $T/T_0$; control KMS $=1.000$, control det $1.01$ to $1.24$)
Two-sided, chart vacuum, $\kappa=0.1$:

| gen | L | y0=2.5 | y0=5.5 | y0=10.5 |
|---|---|---|---|---|
| (L) | 400 | 1.121 (0.10) det 1.31 | 1.135 (0.15) det 0.97 | 1.069 (0.12) det 0.61 |
| (L) | 600 | 1.147 (0.12) | 1.116 (0.13) | 1.086 (0.15) |
| (L) | 800 | 1.158 (0.13) det 1.35 | 1.107 (0.12) det 0.94 | 1.095 (0.16) det 0.62 |
| (W) | 400 | 1.561 (0.44) | 1.226 (0.33) | 1.034 (0.04) |
| (W) | 800 | 1.550 (0.44) det 1.49 | 1.236 (0.35) det 0.80 | 1.040 (0.05) det 0.90 |

Stationarity defect (off-diagonal / diagonal of the state in H's eigenbasis, window): (L) 0.26, 0.22, 0.20 at 400/600/800; (W) 0.35, 0.30, 0.27. Error against size: no clean fall (y0=2.5 rises 1.121 to 1.158; y0=5.5 falls 1.135 to 1.107; y0=10.5 rises); only the defect falls slowly. $\kappa$ scan, (L), 800, y0=5.5: 1.098 ($\kappa$=0.05), 1.107 (0.1), 1.042 (0.2).
Static vacuum: fit 0.90 to 0.97 with residual 0.4 to 0.7 (no thermal relation) and detector $0.13$ to $0.19\,T_0$: cold. One-sided chart (L): 1.32 to 1.60, residual 0.4 to 0.6, not thermal. (W) one-sided: erratic, even a negative sign ratio at some y0 (seam of the ring is the wall): not usable.
Antiperiodicity, (L) two-sided chart, 800, y0=5.5: ratio $G^>(-i\tau)/G^<(-i(\tau-\beta_0))$ = 0.836, 0.916, 1.000, 1.092, 1.196 at $\tau/\beta_0$ = 0.2 to 0.8: real, positive (antiperiodic); residual 0.12 at $\beta_0$, 1.0 at $\beta_0/2$, 17 at $2\beta_0$. The deviation is of shape, not period or sign. (The value 1.000 at 0.5 and the pairing of the ends are forced by particle-hole symmetry: one test, not five.)
Half turn: singular values of $G^>(-i\beta_0/2)$ at $y_0$: 0.0336, 0.0294; of the equal-time cross-correlator $y_0\to-y_0$: 0.0268, 0.0268 (agree to 10 to 26 per cent).
$W=i\log U_e$: max entry at distance $d$ (m=0.002): 1.0, 0.50, 0.33, 0.20, 0.0997, 0.0495, 0.0188, 0.0077 at $d$=1,2,3,5,10,20,50,100: $\approx1/d$ out to about 50, then a floor 0.0065 (ring); (m=0.3): exponential, $1.4\times10^{-2}$ at 10, $5\times10^{-4}$ at 20, $3\times10^{-8}$ at 50. $W_{loc}$: nothing beyond $d=1$.
Whole count (WC), $F$ unitary to 2e-15: chart state defect 0.95 (folded) or 0.5 to 0.56 (unfolded), KMS fit on the grid edge ($T/T_0=3.33$), residual 1.0 to 1.15, sign ratio 1.6 to 3: not thermal, not even stationary; static: fit 0.8 to 1.1, residual 0.4 to 0.8, cold. Sanity (check_wholecount.py): a right-mover at $N=0.46$ advances 8.2 places in three periods against $3NB=41.6$; at $N=0.76$ 40 against 68.5; at $N=0.90$ 80 against 81: the gated step reflects and slows bodies, so it does not realise the clock $N$ near the middle.
Turn table ((L), chart, 800, y0=5.5, r=15/30/60; rows in results.json 'turn_table'): at $\lambda_t=0$ $|G^>|=|G^<|$ (0.104, 0.086, 0.062) and the phase of $G^>(30)$ is $-0.37\pi$ (oscillation); as $\lambda_t$ grows $|G^<|$ at r=60 rises monotonically to 1.95 at $\pi/2$ while $|G^>|$ first falls (0.062 to 0.0145 at $0.19\pi$) and then recovers to 0.134, its phase going to 0 (real: Euclidean). So the oscillating coil straightens into a real, positive curve at $\lambda_t=\pi/2$ with the two orderings related by a shift of about $\beta_0$; the non-monotonic $|G^>|$ is the negative-energy window modes growing as $e^{|E|r\sin\lambda_t}$.

## Predictions: held / failed
P1 partly: chart + (L) roughly thermal (+7 to +16 per cent, residual 0.1 to 0.16 of amplitude), static cold, one-sided not; the error does NOT fall with size within 400 to 800. P2 held (sign +, $\beta_0$ beats $\beta_0/2$ and $2\beta_0$ by 6 to 400 fold). P3 mixed: (W) worse near the middle (+55 per cent), better than (L) at $y_0=10.5$; non-locality measured ($1/d$). P4 failed for this realisation. P5 held weakly. P6 held for the detector (1.3, 0.95, 0.6 with distance; the fit is flatter). P7 held.
## Slips / limits
Window $|E|\le6T_0$; the detector has bias (control up to 1.24); no hostile read; (W) uses a ring with a seam of N jumping from +1 to -1 and the two-sided $W$ not an infinite line; the unfolding of branches was a crude diagnostic (all branch numbers 0 in the window). Not tested: other whole-count realisations (delay lines, staggered patterns), $\kappa$ and $L$ giving more modes than ~50 per $T_0$, the proper (Schwarzschild) profile.
