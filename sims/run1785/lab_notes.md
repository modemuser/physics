# Run 1785: is the fitted slope of the mixing amounts a thirtieth of a half turn?

Exploration; a lead, never a result. Folder checked free.

## Searched first
`registry.py find` and `seen.py` for the slope and for pi/30 (see the commands in the coordinator's turn): runs 1782 to 1784 (CRY-846, 847, 848) hold the fitted island; nobody tried this value. Run 1783 tried c = 2 pi i/30 (a purely imaginary slope), which fails.

## What is tested, and why

Looking at the one surviving island of the linear rule h = p (1 + cF), c = 0.03022 + 0.28733 i (run 1784, fitted), the coordinator noticed BY EYE, AFTER the fit:
|c| = 0.28891 against 1/sqrt(12) = 0.288675, and arg c = pi/2 - 0.10479 against pi/30 = 0.104720.
So the candidate, with no fitted number: c0 = (i/sqrt12) e^{-i pi/30} = 0.030175 + 0.287094 i.
pi/30 is half the angle of one tick (thirty ticks a turn); 1/sqrt12 is 1/(2 sqrt3). This is a post hoc reading of a fitted number: look-elsewhere applies.

## Predicted (before computing)
- c0 lies 0.00005 and 0.0002 from the island's centre, inside its stated width (under 0.001 in Re c, about 0.0025 in Im c), so it should score as a hit under the review's errors (chi^2 of order 1 to 3), with delta near 1.16.
- Neighbouring 'natural' values (modulus 2/7, 0.29, 1/4, tan(2/9)...; angle 1/10, 1/9, 2 pi/30, pi/24, pi/36) should mostly fail: the island is narrow. If many pass, the match means little.

## Results (numeric; `check.py`, `check_output.txt`; run 1784's scorer, masses held exactly, only each sector's (A, delta) free and fixed by its two mass ratios)
- $c_0 = \dfrac{i}{\sqrt{12}}\,e^{-i\pi/30} = 0.030175 + 0.287094\,i$: a hit under the review's own errors. $\chi^2 = 0.60$ over nine numbers, largest residual $0.52\sigma$. It gives $|V_{us}| = 0.22516$, $|V_{cb}| = 0.04195$, $|V_{ub}| = 0.003771$, $|J| = 3.18\times10^{-5}$, $\delta = 1.1590$ against $0.22517(68)$, $0.04189(^{+81}_{-69})$, $0.003763(^{+88}_{-83})$, $3.16(^{+13}_{-11})\times10^{-5}$, $1.154(25)$. The fitted centre itself scores 0.59.
- How selective. The angle is sharp: with modulus $1/\sqrt{12}$, angle $1/10$ in place of $\pi/30 = 0.10472$ gives $\chi^2 = 49$ ($5.9\sigma$); $1/9$, $2\pi/30$, $\pi/24$, $\pi/28$, $\pi/32$, $\pi/36$, $0$ all fail. The modulus is loose: at angle $\pi/30$ the moduli $0.29$, $7/24$, $2/7$, $\cos(\pi/30)/\sqrt{12}$ also pass ($\chi^2$ 1 to 3.1); $3/10$, $1/4$, $2/9$, $\tan(2/9)$ fail. So the data pin the angle to about $\pm0.002$ rad and the modulus to about $\pm1.5$ per cent (0.284 to 0.291).
- 14 of the 121 slopes of the grid hit; the grid was built round the fit, so that ratio is not a chance rate.

## Standing
A lead. The value was read off a fitted number by eye, after the fit: among "natural" small angles and moduli a match of this quality in the angle has a chance of a few per cent, in the modulus much more. What it is worth depends on whether the structure gives $1 + c_0 F$: $\pi/30$ is half the angle of one tick; $1/\sqrt{12}$ has no derivation here.

## Limits
- The down type sits on the branch with its lightest eigenvalue negative (as in runs 1782 to 1784).
- The electron: run 1783 found that with the electron on its Koide branch a linear rule $p(1 + cF)$ fails ($\chi^2$ 48); not re-tested here with $c_0$.
- Masses at mixed scales, squares of eigenvalues, left rotations only, hop weighting; no running. The sign of $J$ is the convention of the day.
- Leptons' mixing not computed.

## Slips
None in the computation. The prediction (a hit at $\chi^2$ of order 1 to 3) held; the prediction that neighbouring values mostly fail held for the angle and failed for the modulus.
