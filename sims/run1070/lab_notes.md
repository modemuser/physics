# Run 1070: a bound body in three dimensions, in the field of a point mass (19 Nov 2026)

Why: we chose three dimensions after run 1069 (one dimension: Schrodinger's bound state to 0.9%, nothing erased
over a site with its neighbours).

Setup: the step with spin of run 1023 on 48^3, the dwell sign the parity of the site (the body of ticking.tex),
m = 0.5. Field from outside, not joined: U = bg + M (1/sqrt(r^2 + 2^2) - 1/sqrt(20^2 + 2^2)) inside r = 20 and bg
outside, M = 0.63, bg = 0.002 (largest field 0.29). Bound state: a Gaussian guess is stepped 2000 times and the
part with one phase per step is filtered out (a Hann window at the target phase); the phase is read off again
and the filter repeated over 3000 steps. Checked by the size of T psi - e^{-iE} psi.
Schrodinger on the same sites: H = V - (1/2) div((1/M) grad), V the step's own energy at rest in the local field
and 1/M the second slope of its law at p = 0 in the local field; lowest state by Lanczos.
Amounts: the single amount of one step, bare and through a site with its 8 neighbours, C = (1 + mean of 8)/2.

Predictions, before the run:
- T1. The filter converges to a state of the step: residual below 1e-4.
- T2. Binding energy within 10% of Schrodinger's (the body is only about 3 wavelengths across here).
- T3. Half the weight on each sublattice, to 1e-3.
- T4. The pattern through the box is the same from one step to the next (to the size of the residual).
- T5. Through the box nothing is taken back (negative share below 1e-6); at bare sites a great deal.

## Results, first field (steep: core 2 sites, largest field 0.29)

- T1: residual 1.7e-4 after three filters (not below 1e-4; it stopped falling). Missed.
- T2 FAILED: binding 1.862e-2 against Schrodinger's 1.292e-2, +44%. Size 8.2 against 10.5; weights differ by 0.53.
- T3 held: 0.500000 on the even sites.
- T4 held: the pattern through the box changes by 4.6e-5 from one step to the next; 0.63807 written at both.
- T5 FAILED: negative share through the box 2.5% (amounts between -9.9e-5 and +3.8e-3); bare 25%.
- In this field the rest energy goes from 0.4988 far away to 0.3564 at the centre and 1/M from 1.82 to 0.64: the
  mass changes by a factor 3 across the body and the field by tens of per cent from site to site. My reading,
  not checked: (a) with such a 1/M(x) the Schrodinger operator depends on the ordering I chose
  (div (1/M) grad), so the 44% is not a clean test; (b) the two sublattices cancel only where neighbouring sites
  read nearly the same field. Run 1069's well was 30 sites wide.
- So this field does not test the claim where it is made. Second field: a gentle well, core 6 sites, M = 0.6
  (largest field 0.10), a heavier body m = 1.0 so that it stays small (expected rms radius about 5).
  Predictions for it: binding within 5% of Schrodinger's; negative share through the box below 1e-4; the rest as
  before.

## Results, second field (gentle: core 6 sites, largest field 0.076, m = 1.0)

- T1 held: residual 5e-6.
- T2 held: binding 8.566e-2 against Schrodinger's 8.293e-2, +3.3%. Size (rms radius) 4.35 against 4.49; the
  weights differ by 6.4%. (Schrodinger's second level binds by 5.44e-2.)
- T3 held: 0.500000. T4 held: 1.90459 written at both steps; the pattern through the box changes by 1.6e-6.
- T5 held: through a site with its 8 neighbours the negative share is 2.9e-9, at the level of the residual
  (amounts between -7e-12 and +9.3e-3). Bare: 0.3%.
- Here too 1/M changes across the body (0.63 far away, 0.34 at the centre; the mass is an angle and m = 1.0 is
  large), and the energy still agrees to 3%.

Both fields together: in a well that is gentle on the scale of the lattice, the body bound in three dimensions
is Schrodinger's state to 3% in energy, keeps its shape, and erases nothing over a site with its neighbours. In
a field that changes by tens of per cent from site to site it erases 2.5% through that box, and my comparison
with Schrodinger is not clean there. Field from outside; the body's own field not joined; 48^3; two fields.
