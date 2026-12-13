# run2381: where the three quarks sit, asked of the roots

## Searched first
CRY-NEW-166 (run 2380: the light part chosen at one raster step; the quark part left), particles.hadrons.baryon.

## What is asked
The raster's neighbours sit at |r|^2 = 2, a root's length; read the quark roots of hadrons.baryon as places. Their
mutual products <a, b> give the distances |a - b|^2 = 4 - 2 <a, b>.
## Prediction (written before looking at the products)
Q1. All three pairs alike (<a, b> = 1): the quarks are mutual neighbours, the light part as chosen in run 2380.

## Results (out.txt; hadrons.own_light_by_roots; test test_particles.test_the_nucleons_own_light)
Q1 FAILED: the pairs are not all alike. Like quarks (uu in the proton, dd in the neutron) have <a, b> = 1, one raster
step (|a - b|^2 = 2); unlike quarks (ud) have <a, b> = 0, |a - b|^2 = 4.
The unlike pairs carry the same charge product in both nucleons and cancel in the difference:
    light(proton) - light(neutron) = [ (4/9)/sqrt2 - 2/9 ] - [ (1/9)/sqrt2 - 2/9 ] = 1/(3 sqrt2)   (alpha hbar c / u)
                                   = 0.2692 MeV with u = 6 hbar/(m c).
So run 2380's number stands, now forced by the roots rather than chosen: Delta_EM = alpha hbar c/(3 sqrt2 u), and the
quark part Delta_q = 1.5625 MeV. What still rests on a choice: the raster's unit u (run 2371). Standard estimates of
the light part are larger (0.6 to 1 MeV, from memory); ours is a third of a like pair's light at one step.
