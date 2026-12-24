# Run 2956: the second and the fourth put-in dissolved, and a dictionary between ticks and charges

Two equation chapters (test_shared_turns, test_ticks_and_charges), two new modules. The central equation's formula is unchanged; its put-ins are three.

## Searched first

Runs 2953 to 2955 (brackets, fewest turns, ticks on the coil), 2941 and 2949 (clocks, pairs of ticks), whole_body (first counts of two loops). Three searches of the records by words found nothing on shared turns or on delta as a chance.

## Tested and why

The owner: put-ins 2 and 4 sound contrived and must be found in the algebra; a sentence that names a quantity can be said in ticks, charges or mass.

## By hand

A turn g between two halves that are not told apart gives g^(1/2) to one and g^(-1/2) to the other. A side made by one tick lies along that tick, so an area needs an even and an odd one.

## Predicted before running

Both exact: held. That the equation's x is half of a step that is itself a step came out of the probe.

## Results

In the records (ONE-694, ONE-695).

Checks: eleven red before, then green. Thirty-two of thirty-seven touched chapters green. The guards test_config, test_numbers, test_one_text and test_order_in_use fail as before this run; test_numwatch too, its list longer by the empty PUT_IN of the two new modules.

## Slips

Three older chapters checked the put-ins by count or by word (test_fewest_turns, test_one_frame, test_pairs_of_ticks). Their lines were changed to the new put-ins, no check of physics among them; the count is now held in test_shared_turns and test_one_frame.

## Limits

The even share was tried against twelve others, on the electron alone; that is no proof for every body. That each half takes one of the two turns, and that ticks share a side by their size, are still put in. The dictionary is on the 261 vectors, not proven for the whole lattice.
