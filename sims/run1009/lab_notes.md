# Run 1009: a rule that writes the forced amount at rest (2026-11-17)

Run 1008 and `Source.lean`: a body at rest must write m/(2 omega)^2 bits per step, its mass over the local ruler,
or momentum is not conserved. Question: is there a rule in ticks and bits that writes this amount, and what does
it cost on the lattice?

In counts (lambda = 1): T = 2 alpha ticks and H = 2 omega bits per cell, T + H = 2, U = H - T. Rules for the number
r of ticks a matter site writes down per step, with A = avg T the ticks arriving:
- absorber (paper I):  r = k A            (each arriving tick with chance k)
- clocked (run 1000):  r = k A / H        (chance k/H)
- forced:              r = k / H^2        (a fixed demand over the node count; chance k/(A H^2) per arriving tick)
The rule in time with a source: T(t+1) = 2 avg T(t) - T(t-1) - 2 r. H is read through the kernel (H = 2 - avg T)
or on the site itself (H = 2 - T).

`forced1009.py`: the rule itself on the lattice, matter on every site, 256 sites across, 140 steps, switch-on over
48 steps, Gaussian blobs of width 1.5 sites with total k = K.

Predictions, written before the run.
F1. Forced with H read through the kernel is stable for K = 0.02 to 2. Read on the site it is unstable (as the
    clocked rule was): the site's own value belongs to the other colour of the checkerboard, and the term couples
    the two colours with the sign that pushes the alternating mode past its limit.
F2. One blob: the field outside is that of a source Q, r U = 2Q/pi to 0.2% at 16 and 32 sites, for every rule.
F3. Two blobs 16 sites apart: the relative drop of one source per unit of the other's potential is
    1/(1 + 1.5 s) for the forced rule, s = 1 - Q/(2K) the blob's own shielding: about 0.99, 0.97, 0.87, 0.7 at
    K = 0.02, 0.1, 0.5, 2. Absorber: 0.50 falling slightly. Clocked: as in run 1000 (0.99, 0.97, 0.87, 0.69).
    Forced and clocked differ only at second order in the potential, so here they nearly coincide.
F4. One cell, Monte Carlo (the test of run 1001): with a demand that does not depend on how many ticks land, the
    bits in the cell vary less than independent coins would give, so the ruler reads low:
    (R - 1) x (mean bits) between -1 and -0.4 (clocked: +0.29; absorber: 0).

Results, lattice (`res_lattice.json`).
- F1 half wrong. Forced is stable for K = 0.02 to 2 with H read through the kernel, as predicted, and also with H
  read on the site itself, which I predicted unstable. (For the clocked rule in run 1000 the site reading was
  unstable in the two-step form; here both run under the rule itself.) Q differs by 0.1% to 3% between the two
  readings.
- F2 held: r U/(2Q/pi) = 0.9982 at 16 sites and 0.9995 at 32, the same for all rules and strengths.
- F3 held in the limit, coefficient wrong. Drop of one source per unit of the other's potential:
    K      absorber   clocked   forced   forced, own shielding s   1/(1 + 2 s)
    0.02   0.4997     0.9891    0.9844   0.0087                    0.983
    0.1    0.4981     0.9497    0.9290   0.0410                    0.924
    0.5    0.4912     0.8206    0.7530   0.1613                    0.756
    2      0.4736     0.6436    0.5156   0.3786                    0.569
  The forced rule gives the full potential for weak bodies (0.984 at s = 0.009, tending to 1) and falls as about
  1/(1 + 2 s), not the 1/(1 + 1.5 s) I had worked out for a point body; the miss is 0.3%, 1.4%, 6.5% and 19%.
  Forced and clocked differ more than I expected already at K = 0.1.

Results, one cell (`res_ruler.json`). F4 wrong, and the test is not fit for this rule. Absorber 0.000, clocked
+0.27 to +0.29 as in run 1001. Forced: R - 1 = +0.42 to +0.51 at every size. In this test every bit in the cell is
one the body has just written, so the demand c/h^2 feeds on itself: the map h -> c/h^2 has slope -2 at its fixed
point and the count flips between high and low. That is an oscillation of the test, not a reading of the ruler. On
the lattice a body's own bits are the share s of the bits at its site and the same slope is 2 s.

Second one-cell test (`ruler2`), with bits from elsewhere in the cell: each walker that lands is a bit already with
chance 0.45; the ticks are then written by the rule; the demand reads all bits of the previous step.
Prediction (before the run): (R - 1) x (mean bits) below 0.1 in size for clocked and forced, forced about twice
clocked; absorber 0.

Results, second one-cell test (`res_ruler2.json`), own share of the bits about 0.11:
(R - 1) x (mean bits): absorber 0.000 +- 0.003; clocked +0.007 to +0.015; forced +0.083 to +0.137 (W = 1024 to 64).
The prediction held for the clocked rule and for the size class of the forced one (0.137 at W = 64 is above my 0.1);
the ratio forced over clocked is about ten, not two. So the forced rule also costs the exact ruler, by about 0.1 over
the number of bits per cell when a tenth of the bits are the body's own, and the error goes away as cells hold many.

Summary. At rest there is a rule in ticks and bits that writes the forced amount: a matter site writes k/H^2 ticks
down per step, a fixed demand over the node count of its cell, as long as that many arrive. Under the rule in time
it is stable, leaves the outside field that of a point source, and gives the full reduction by the other body's
potential for weak bodies. Costs: the reduction falls as 1/(1 + 2 s) with the body's own shielding; the exact ruler
is lost at order (own share)/(bits per cell); above a strength of 8/g on one site (`Source.forced_cell_ticks`) the
demand cannot be met. Not done: the body in motion.
