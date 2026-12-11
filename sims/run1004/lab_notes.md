# Run 1004: moving matter in the scattering walk (box W25) (2026-11-15)

Question: `Scatter.lean` proves that the walk reads as the wave rule for matter fixed in time. All moving-matter
results of paper II (runs 979-995) use the three-term rule with k depending on time. Does moving matter keep its
field in the walk?

## By hand, before any run

Only three fields of the walk matter for the reading: m(x), the mean of the amplitudes arriving at a cell;
the stub; and beta(y), the mean arriving at a corner site. With the stub in the variable l = sqrt(k/(1-k)) h, in
which every step is orthogonal for any k(x, t):

    alpha_t   = (1 - k_t) m_t + sqrt(k_t (1 - k_t)) l_t
    beta_t    = 2 down(alpha_t) - beta_{t-1}
    m_{t+1}   = 2 up(beta_t) - 2 alpha_t + m_t
    l_{t+1}   = l_t - 2 alpha_t sqrt(k_t / (1 - k_t))

For k fixed in time this gives alpha_{t+1} = 2 (1 - k) up(beta_t) - alpha_t and hence the wave rule. In a steady
state at a matter cell m grows by 2 alpha k/(1 - k) per tick and the stub falls to match: the cell hoards, and the
reading stays put only because the two cancel. When k changes the cancellation changes:

    alpha_{t+1} = 2 (1 - k_{t+1}) up(beta_t) - 2 alpha_t + [(1 - k_{t+1}) m_t + sqrt(k_{t+1}(1 - k_{t+1})) l_t]

and the bracket is alpha_t only if k_{t+1} = k_t.

Variants:

- V0  three-term rule with k(x, t). Run 982. Reference.
- V1  the walk, stubs fixed to the lattice (the formulas above). Orthogonal at every tick.
- V2  the walk, stub amplitude carried along with the matter (l shifted by v per tick).
- V3  no hidden amplitude: alpha_{t+1} = 2 (1 - k_{t+1}) up(beta_t) - alpha_t, beta_t = 2 down(alpha_t) - beta_{t-1}.
      This is the walk with the bracket set to alpha_t; fields on cells and corner sites, updated in turn.

## Predictions (written before the runs)

- V0 reproduces run 982 to all printed digits.
- V3 = V0 up to the time at which k is read (extra term 2 (k_t - k_{t+1}) up(beta_t), bounded): passes like V0.
- V1 fails. A cell the blob has passed gives back its hoard, about 2 alpha k/(1 - k) per tick of dwell, about twice
  what it absorbed. Expect tau above 1 behind the blob, behind different from ahead, and the far field not Q/pi.
  The size should grow as the speed falls (longer dwell).
- V2 fails worse: the stub's hoard grows with the age of the matter and arrives at cells whose links hold nothing
  to cancel it. Expect a reading far below the static one at the front, growing with T.

Setup as run 982: N = 256, T = 110, ramp 30, sigma = 1.5, K = 0.5, v = 0.1, 0.3, 0.6, also v = 0.

## Results

Engine check (`check1004.py`, 24^3, random k fixed in time): up(down f) = avgL f to 1e-16; V1 and V3 obey the
three-term rule to 3e-15.

Full runs (`move1004.py`, 16 jobs, table in `report1004.txt`):

- V0 = run 982, difference 0 in every printed number.
- v = 0: all four agree to 1e-10 in d*U and 1e-12 on the axis, ramp included.
- V3: side value as V0. Ahead and behind differ by a dipole, d*U = (Q/pi)(1 +- v/(2d)): the matter is read half a
  tick later. With distances taken from xf + v/2, V3 against V0 at d >= 16 where the field has arrived: worst
  relative difference 3e-5 (v = 0.1), 1.1e-4 (0.3), 5.5e-4 (0.6). Passes, as predicted.
- V1: fails, as predicted. Side d*U at d = 24: 0.024, 0.003, 0.005 (v = 0.1, 0.3, 0.6) against 0.302, 0.315,
  0.372. Ahead 0.03 to 0.12. Behind negative (tau up to 1.05 on the axis behind). Q read as 0.985 against 0.945.
  The stub's hoard is -9.8, -3.4, -1.7: as 1/v, the dwell time. The predicted growth of the damage as the speed
  falls shows in the hoard, not clearly in the field (at v = 0.1 the blob has moved only 11 cells in 110 ticks).
- V2: fails worse, as predicted. tau between 0.05 and 2.06 at v = 0.6; d*U at d = 8: 2.2 ahead, -2.1 behind.
  Stub hoard -17.6 to -19.4 at all speeds: it is set by the age of the matter. Growth of the error with T is
  inferred, not run.

Afterwards: `Scatter.halfstep_wave` (Lean) proves that V3 reads as the wave rule plus 2 (k_{t+1} - k_{t+2}) up(beta).

Conclusion: the walk with stubs is a first-order form for matter at rest only. For matter that moves the rule is
V3, the half-step rule. Not redone with V3: the other moving-matter runs (box W30).
