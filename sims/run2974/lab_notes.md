# Run 2974: the neutron-proton step with the equation's quarks

observer.particles.neutron_proton_step reads the central equation; its row in pdg_views and sheets/pdg.json follow; the freeze-out tests' reasons say whether the neutron decays from the number itself.

## Searched first

ONE-168 (one electron of step on the ring), ONE-171, ONE-502 (the two pieces against BMW), run 2787's chapter.

## Tested and why

The owner: do the nucleons gain from the new equation; switch it over. The chapter still had the older masses.

## By hand

The sign: down is heavier than up while the scales are less than ten apart.

## Predicted before running

A quark piece of about 2.3 MeV, inside BMW's error; the neutron decays; the whole step too large: held.

## Results

In the record (ONE-717).

Checks: seven new or changed tests red before, green or an expected failure as stated after. The chapters that read the step (pdg_views, bbn_targets, freeze_out, particles_observer) green; the guards test_config, test_numbers, test_one_text, test_order_in_use and test_numwatch fail as before this run, test_paper as before a merge.

## Slips

A first scratch took one scale for all three families; that puts the top at 23 GeV and was dropped. The test of the two pieces' ratio had been green for a wrong reason.

## Limits

Bottom and top are measured inputs. The route to 2 GeV was chosen because the package's one loop runs too little; by that loop the PDG's step would be missed. The texts of the book that print 0.270 MeV are older than this run.
