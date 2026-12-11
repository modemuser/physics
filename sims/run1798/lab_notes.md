# run 1798: Bullet Cluster with displaced worlds (impact-parameter objection to ThePincer)
Exploration: a lead, not a result. All astrophysical inputs FROM MEMORY (as in sims/batch6/ThePincer/run.py: gas 85%, sigma_gas 150, galaxies 15%, sigma_gal 120, at +-350 kpc, W = 5.4).

## Searched first
- registry find "Bullet cluster impact parameter": 7 records, CRY-931 (ThePincer) is the match; its own OPEN note is exactly this objection (head-on assumed in every world; share stopped ~ (src/python/physics/width)^2 by hand; needs kernel several hundred kpc wide). Not computed there.
- seen.py "colliding clusters gas stopped", "Bullet lensing": nothing beyond the night-6 notes. registry find "other worlds displaced kernel": no new record.
- Read: notes/batch6/ThePincer.md + run.py (geometry reused), KernelFromSPARC.md, WhatDiffersBetweenWorlds.md.

## Model (stated)
- Worlds n=1..N (N=40000, weight W/N each). Cluster A (-350,0,0)+dA, B (+350,0,0)+dB, 3D displacement; x = collision axis, projected along z. Each cluster: gas 0.425, galaxies 0.075.
- V1 dA,dB independent; V2 dA=dB (control). Kernel: isotropic direction, radius uniform on [10,R] kpc (K~1/d^2), or Gaussian per-axis rms sigma.
- b = |transverse (y,z) part of dA-dB|. Assumed: stopped share s = exp(-b^2/(2 rc^2)), rc in {100,150,250}. Stopped gas (share s of both clusters' gas, 0.85 s total) sits at the pair midpoint, width 150; unstopped (1-s) stays at the cluster positions, width 150; galaxies at the cluster positions, width 120.
- T1: all worlds at the same phase (passed through). T2: along-axis separation S = 700 + dBx - dAx; if S<0 the pair has not collided: s=0 and the pair sits at the midpoint c +- |S|/2 (gas attached to clusters). If S>=0: as T1.
- Surface density = 2D projected Gaussians (z projected out), evaluated on y=0 line. Lensing convergence = same with 50 kpc beam (sigma^2 + 50^2).
- Peak = global argmax on x in [-1000,1000] step 10; ratio = mean(Sigma(+350),Sigma(-350))/Sigma(0).

## Predictions (before the run)
1. V2 control: stopped share stays 1 for transverse-equal shift (b=0), peak stays at x~0, ratio ~0.2-0.4 as in ThePincer (0.24-0.39).
2. V1 Gaussian: mean s = rc^2/(rc^2+2 sigma^2) (b^2 has two components with variance 2 sigma^2). For uniform-radius kernel per-axis variance ~R^2/9, so s ~ rc^2/(rc^2+2R^2/9).
3. Peak moves to galaxies only when s <~ 0.2-0.3, i.e. 2 sigma^2 >~ 4 rc^2: sigma >~ 1.4 rc (~210 kpc for rc=150), R >~ 600 kpc. But then the kernel is as wide as the cluster, so smearing may keep the ratio below 1 even then: I expect ratio crossing 1 only for R >= 600-1000, rc=100-150, and not for rc=250 unless R=2000.
4. T2 lowers stopped share (not-yet-collided worlds) when displacement along x is >700; effect small for R<=300, moderate for R>=1000 (modestly helps the galaxies).
5. Needed width (hundreds of kpc) is probably incompatible with SPARC (tens of kpc) and with 0.02 r_half (a few kpc at most).

## Results (results.json, out.txt; N=40000 draws/kernel, ~1 min)
- Peak of total surface density AND of the 50 kpc-beam convergence: x = 0 (stopped gas) in ALL 96 configurations (V1, V2, both kernels, all R/sigma, all rc, T1 and T2).
- Best ratio Sigma(+-350)/Sigma(0) in V1 (highest over everything): 0.69-0.70 (Gaussian sigma=100 rc=100; uniform R=600 rc=100). Never reaches 1.
- V1 mean stopped share <s>: U R=100: 0.80/0.90/0.96 (rc 100/150/250); R=300: 0.34/0.53/0.75; R=600: 0.14/0.24/0.45; R=1000: 0.06/0.11/0.24; R=2000: 0.02/0.04/0.09. Gaussian sigma=100: 0.33/0.53/0.76; 300: 0.05/0.11/0.26; 600: 0.01/0.03/0.08.
- Ratio in V1 is NON-monotonic in width: rises while the stopped share falls, then falls again as the kernel smears the cluster/galaxy peaks. E.g. rc=150, U: R=100 0.25, 300 0.47, 600 0.59, 1000 0.61, 2000 0.51; G: 100 0.47, 300 0.49, 600 0.37.
- V2 control: <s>=1, peak at 0, ratio 0.21-0.43 (ThePincer: 0.24-0.39 on its grid; consistent).
- T2: negligible (<s> lower by <= 0.02; ratios change by <= 0.01). Worlds with S<0 are few and had mostly already unstopped gas.
- Kappa (50 kpc beam) is within +0.01-0.03 of the sigma ratios.
- Reference limit (computed after, by hand script): if every world's gas were unstopped and the worlds were NOT displaced, the ratio would be 9.2 (6.8 with beam). So the ratio is huge when gas is not stopped; the kernel needed to unstop it (b >~ 2-3 rc, i.e. displacement of several hundred kpc) smears the cluster peaks (sigma 150, separation 350) away. That is the cause of the ceiling ~0.7.

## Predictions vs results
- Pred 1 (control) held. Pred 2 (<s> formula) held roughly (e.g. U R=300 rc=150 predicted 0.40 by rc^2/(rc^2+2R^2/9) with R^2/9 over the [10,R] law, found 0.53: radius uniform on [10,R] has E[d^2]=R^2/3 so per-axis R^2/9 ok; slip is mine: with a Gaussian approximation exp(-b^2/2rc^2) the mean is larger for non-Gaussian tails; low-b excess).
- Pred 3 WRONG in outcome: I expected a crossing of ratio 1 at R>=600-1000 for rc<=150; it never crosses 1. The smearing limit sets in before the gas share is low enough, and the maximum is ~0.7.
- Pred 4 right (small T2 effect; I expected a modest help, found none).
- Pred 5 right on the width needed (hundreds of kpc) but moot: no width works.

## Limits
- 1D-slice peak on y=0 only, 2D Gaussians projected; the full 2D map not searched (a peak off-axis would not count). Stopped-share law exp(-b^2/2rc^2) assumed. T2 crude (no real dynamics). Gas and galaxy shapes idealised; every astrophysical number from memory. Worlds treated as independent draws, no correlation between displacement of A and B beyond V2.
