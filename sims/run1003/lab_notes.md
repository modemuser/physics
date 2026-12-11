# Run 1003: the wave rule as the reading of a scattering walk (2026-11-15)

Question (box "wave from amplitudes"): is the second-order wave rule of paper II something a walker with
amplitudes does, so that it need not be assumed?

Derived by hand before any code. The rule at c² = 4 is α(t+1) = (4(1 − k)·avg − 2)·α(t) − α(t−1), and avg is two
half steps (cell → corner site → cell). A three-term walk on half steps, read at whole ticks, gives it; the
first-order form of that walk is amplitudes on the links with the reflection "twice the mean minus itself" at every
node. Matter needs one extra closed channel per cell (stub) with weight k in the mean, whose amplitude returns
reversed. Prediction: reading = wave rule exactly; Σ[mean_e b² + k/(1 − k)·h²] conserved; α² ≤ (1 − k)·sum.

`scatter1003.py` (12³ periodic, random k on 30% of the cells, random amplitudes, 400 ticks):

    kmax 0.50: residual against the wave rule 1.1e-15, drift of the sum 2.2e-16
    kmax 0.95: 1.8e-15, 4.4e-16
    kmax 0   : 1.0e-15, 2.2e-16

`abrupt1003.py` (16³ periodic, c² = 4, matter present from the first tick in a uniform field ½, 4000 ticks). Three-term
rule from α(0) = α(1) = ½; walk from every link at ½, stubs empty.

    one cell k = 0.5 : three-term max|α| 15, 149, 300, 599 at t = 100, 1000, 2000, 4000; walk ≤ 0.541; sum to 1e-15
    blob K = 0.5, σ 1: three-term 4.1, 39.6, 79.4, 158.7;                                  walk ≤ 0.792; sum to 6e-14

Both as predicted. Output in `results1003.txt`. Proven afterwards on the unbounded lattice: `Physics/Scatter.lean`.

Not done: moving matter in the walk (box W25).
