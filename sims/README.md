# Simulation code for the numerical statements

Each folder is a copy of one numerical run: its code, its lab notes (`lab_notes.md`, with the
pre-registered predictions, the checks and the results) and its small result files.
Raw arrays (`*.npz`, `*.npy`), per-job outputs, logs, images, compiled libraries (`*.so`) and any
file above 300 kB are left out; the code regenerates them.

Section numbers refer to paper I (`paper/record/statics.tex`). Rows beginning "Wave" or about the clocked rule belong to
paper II (`paper/record/dynamics.tex`), whose own table lists them by its sections.

Python environment: see `../requirements.txt`. Run 928's top integrator is C (`run928/top928.c`);
build `libtop928.so` from it before running runs 928 or 940.

| Statement | Section | Run | Entry points |
| --- | --- | --- | --- |
| Heat at half speed breaks the exact ruler (f = 0.98) | 3 | `run225` (rules of `run205`, notes only) | `run225/probe.py` |
| Two-cell shielding and the next binding correction | 5 | `../run934`, `../run941` | `two_cell_check.py`, `bound_check.py` |
| Two-body Ricci tensor (symbolic) | 5 | `../run226` | `theory_b.py` |
| Large clumps with matter on the even sites only (the earlier computation; the paper now uses run 1006) | – | `run969` | `run969.py`, `report969.py` |
| Coin-toss walkers have no inertia and do not fall | 7 | `run935` | `run935.py` |
| Packets fall and light bends along the rays; leak test | 7 | `run949` | `probe949.py`, `run949.py` |
| Heat records stop the fall; coarse ticks; ray orbits and the m²/6 precession; packet over one orbit | 7 | `run951` | `heat951.py`, `ticks16.py`, `orbit951.py`, `rays951.py` |
| Memory excess of the race with a chaotic source; spacing of reads | 8 | `run940` (source: `run928`) | `run940.py`, `ana940.py`, `fit940.py` |
| Wave on the same kernel: matter at rest reaches the static state | 5 | `run981` | `static981.py` (engine `wave981.py`) |
| Wave: moving matter keeps its field; source strength against speed | 5 | `run982` | `move982.py` |
| Wave: point source along an axis and a face diagonal | 5 | `run979` | `move979.py`, `diag979.py` |
| Wave: marginal stability and the c² < 4 remedy | 5 | `run983` | `stab983.py`, `stab983b.py` |
| Wave: one-cell matter that hops or slides; body-diagonal motion; strong cells and clumps; source strength against speed | 5 | `run984` (runs 984–989) | `batch984.py`, `follow988.py`, `width990.py` |
| Wave: clumps settle (absorbing edges); two bodies moving together | 5 | `run991` (runs 991–992) | `long991.py` |
| Wave: fly-by shielding; pulsating source | 5 | `run994` (runs 994–995) | `rel994.py` |
| Wave: clock-paced conversion gives the full reduction by the other body's potential | 5 | `run998` | `emit998.py` |
| Wave: the clocked rule explored (stability, pairs, motion, clumps) | 5 | `run1000` | `clocked1000.py` |
| The ruler when the conversion chance depends on nearby heat (one-cell Monte Carlo) | 5 | `run1001` | `ruler1001.py` |
| The scattering walk reads as the wave rule; abrupt switch-on, wave rule against walk (paper II, 3.3) | II 3.3 | `run1003` | `scatter1003.py`, `abrupt1003.py` |
| Moving matter: the half-step rule keeps the field, the walk with stubs loses it | II 3.3 | `run1004` | `move1004.py`, `check1004.py`, `report1004.py` |
| The always-move lattice (every site is space): proven statics, moving blob, jumping site against zigzag | II 2–4 | `run1005` | `bcc1005.py`, `check1005.py`, `report1005.py` |
| Paper II's results on matter at rest and in motion with the rule itself, matter on every site: rest, the moving blob, width, diagonals, speed, two bodies, fly-by, pulsating source, ringing clumps, abrupt switch-on, turning ring | II 3–4 | `run1007` | `rule1007.py`, `check1007.py` |
| Two free bodies moving by paper I's energy in each other's field, under three rules for the source: only the forced one conserves momentum | II 7 | `run1008` | `source1008.py` |
| The demand rule for a body at rest (k/H² per step) under the rule in time: stability, outside field, two bodies, one-cell ruler tests | II 7 | `run1009` | `forced1009.py` |
| The forced amount of a moving body read off the amplitudes of paper I's walk in one dimension | II 7 | `run1010` | `walk1010.py` |
| Paper I's walk and the rule in time joined on one lattice in one dimension: momentum and energy with three rules for the writing | II 7 | `run1011` | `joined1011.py` |
| A whole-step walk that feels the ruler (two flip angles in turn), one dimension: free, in a given field, joined to the field | II 7 | `run1012` | `ruler1012.py` |
| The whole-step walk of `Dirac3.lean` in three dimensions: free, falling, bending light in the field of a body; rays of its law and their long-wave limit | II 7 | `run1013` | `walk1013.py` |
| The same walk joined to the field it writes, two unequal bodies, clock alone and with the ruler | II 7 | `run1014` | `joined1014.py` |
| The count of momentum that is kept exactly (bodies after the step, field between the two field values), one and three dimensions, clock and ruler; other rules against it | II 7 | `run1015` | `count1015.py` |
| What a body with a ruler takes back: light and bodies at rest and in motion, the swing of the field at the body, the field outside, the self-repulsion | II 7 | `run1016` | `swing1016.py` |
| How far the taking back can go: a body held at rest that is made narrower; the ripple of period four under a body, with the body held fixed and with the walk; where it grows and where it shrinks | II 7 | `run1017` | `compact1017.py`, `walk1017.py` |
| What stops the ripple: two limits on taking and giving, and a floor at flat (both fail); the body reading the field that arrives, the mean over the eight neighbours (the ripple shrinks, momentum kept) | II 7 | `run1018` | `reads1018.py` |
| Two point bodies released from rest, with the retarded potential and the label: the acceleration before and after the news of the other's fall arrives, against general relativity; other values in place of the label's 4 | II 7 | `run1019` | `twobody1019.py` |
| Checks after the hostile read of paper II: the one-dimensional runs with the arriving field; half the step for the two bodies; the speed of the walk along a body diagonal in both senses; the bodies' own momentum for other label coefficients | II 7 | `run1020` | `adopted1020.py` |
| A body with the ruler writes more than its mass: the excess against the field around it; the walk falling in a field from outside, with and without a field of its own | II 7 | `run1021` | `lone1021.py` |
| The adopted way of carrying the ruler (half the mass flip, a dwell flip about the second axis, half the mass flip, the move): the law, the amounts as the field goes flat, joined to its field in one dimension, the lone body, the fall in three dimensions | II 7 | `run1022` | `carrier1022.py` |
| The adopted step in a given field: one dimension (speed, gain of momentum against rays of the law); three dimensions (packet velocities, the fall of a body, the turn of light); the ripple under the walk with the arriving field and with the field at the site; the amounts site by site; a lone body at four fields | II 7 | `run1023` | `adopted1023.py` |
| Two bodies with the adopted step joined to their field in three dimensions, against the rule of paper I and the bare mass; a packet with and without a field of its own in a field from outside | II 7 | `run1024` | `two1024.py` |
| Checks after the hostile read of the rewritten section 7: the sum over a body in a field with a slope (one and three dimensions, along and across the spin); a uniform field rising in time; the amounts site by site at the start; light on one site after two moves; the amounts on plane waves against the slope of the phase; the fall against the flip angle | II 7 | `run1025` | `checks1025.py` |
| What two bodies in orbit radiate: the power through a far sphere from the exact retarded sum (circular and eccentric orbits, the field and the label) against the formulas and against general relativity; with the rule on the lattice, the work of the sources for one blob and for a pair forced round a circle, and the energy balance of the field | II 7 | `run1026` | `radiate1026.py` |
| Is the stress already in the model: the field's energy and momentum as sums over links; the second count over links against the stress of the force between two bodies at rest | II 3.3 | `run1027` | `links1027.py` |
| Probing the obvious carriers: the rule fed by the energy, the first and the second count; the radiated power of the three potentials together against general relativity (exact retarded sums); on the lattice the links' second count along an orbit at Kepler speed | II 7 (as a probe) | `run1028` | `carriers1028.py` |
| The local law on the lattice: energy kept and momentum pushed at every site; the diagonal parts of the stress from squares of four neighbours, between two bodies at rest | II 3.3 | `run1029` | `local1029.py` |
| What a site could do differently: uneven writing by a body; every turning rule that treats the eight directions alike, and what travels under each | not in the papers (probe) | `run1030` | `turning1030.py` |
| Two steps away: the walk on the 27 links of two steps, every turning rule that gives each of the thirteen kinds of pattern a sign; what travels alike in all directions | not in the papers (probe) | `run1031` | `two1031.py` |
| The rules on the 27 links that mix kinds of the same sort: the range of speeds of a field of one number, of a travelling direction, and whether a thing with two directions travels | not in the papers (probe) | `run1032` | `mixed1032.py` |
| An angle in the turning rule on the eight links: the field's pair becomes a thing with mass; against E^2 = m^2 + q^2 and paper II's law | II 7 | `run1033` | `mass1033.py` |
| The body made from the field's rule against the body of paper II: laws along axes, faces and diagonals; the body's move as a sum over the eight links; its average with its mirror image | II 7 | `run1034` | `compare1034.py`, `heaviest1034.py` |
| The turning rule that carries two fields: the eight links as two fours, the twist, its exact law | II 7 | `run1035` | `fours1035.py` |
| A phase on everything that bounces: the exact law with a mass for the field and for the two fours kept apart; the identity between the steps on 8 and on 27 links; against paper II's body and its mirror image | II 7 | `run1036` | `massrule1036.py` |
| Spin as a rule: the body's move as a walk of one number per link; the angle between the two fours and its exact law; the bound for rules with bouncing | II 7 | `run1037` | `spin1037.py`, `twist1037.py` |
| The two angles as masses: rest phase, inertia, the handed part and packet speeds, against the adopted step | II 7 | `run1038` | `masses1038.py` |
| The ruler as a rule: alternating and steady flips on one pair and on two pairs; the one that has the adopted step's law | II 7 | `run1039` | `ruler1039.py`, `pairs1039.py` |
| The links as quaternions: the 24, the classes; the three flips as one quaternion and the law of a step; the body's move as three axis moves with thirds of a turn | II 7 | `run1040` | `quat1040.py` |
| The quaternion step on the lattice in a field from outside: sizes kept, the forced amount at every step, the pattern at single sites against field and width | II 7 | `run1041` | `lattice1041.py`, `diag1041.py`, `width1041.py` |
| The body of paper II as one octonion: the product, the move and the flips as multiplications, the law as a real part | II 7 | `run1042` | `octo1042.py`, `more1042.py` |
| The two unused directions of the octonion: the waves at p and −p joined; the law for any steady Q | II 7 | `run1043` | `unused1043.py`, `fit1043.py`, `law1043.py` |
| One more doubling (16 numbers) does not keep sizes; flips along the momentum directions (probe, not in the papers) | - | `run1044` | `flow1044.py` |
| What drags: phases on the hops of the quaternion step; an offset of the step count between sites (probe, not in the papers) | - | `run1045` | `drag1045.py`, `offset1045.py` |
| A ring whose step count does not close: sizes, light and matter round both ways (probe, not in the papers) | - | `run1046` | `ring1046.py` |
| Slowed light on a ring with four links that offset the step count; the body's tilt against its speed (probe, not in the papers) | - | `run1047` | `fresnel1047.py` |
| The turns generated by the body's step (a count) | II 7 | `run1048` | `count1048.py` |
| The quaternion step joined to its own field: two bodies, a lone body, a fall | II 7 | `run1049` | `joined1049.py`, `fall1049.py`, `self1049.py` |
| The phase of a wave as two flips of the octonion; the turns that respect the product | II 7 | `run1050` | `both1050.py` |
| One octonion per site at work: the move as three mirrors per neighbour, the 36 quantities, a scan of all 28 turns for dragging (probe) | - | `run1051` | `work1051.py` |
| The offset of the step count on the octonion's links in three dimensions: sheets, a sheet that stops at a line (probe) | - | `run1052` | `links3d1052.py`, `exact1052.py` |
| The body's share on its eight links counted plainly, with the direction, and with the direction twice (probe) | - | `run1053` | `counts1053.py` |
| A ruler for each of the four link directions: which parts of the stress it holds, and the radiation with those (arithmetic) | - | `run1054` | `linkruler1054.py` |
| The Ricci tensor to second order for bodies at rest with a ruler that differs by direction: the one choice that works (exact symbolic) | - | `run1055` | `twobody1055.py` |
| What paper I leaves over for bodies at rest: no trace, no divergence, pairs only, its shape between two bodies (exact symbolic) | - | `run1056` | `look1056.py` |
| A turning body next to another mass: the Ricci tensor at the order mass x spin for a general steady field (exact symbolic) | - | `run1057` | `mixed1057.py` |
| The leftover of a turning body next to a mass is 8 (grad u) x (curl L), the field's own momentum (exact symbolic) | - | `run1058` | `poynting1058.py` |
| Large clumps with matter on every site: gap to a horizon, mass, exterior, surface gravity, cube (needs run 969's table of the Green's function) | 6 | `run1006` | `balls1006.py`, `report1006.py` |

Background to the wave carrier, not cited in the paper: `run975` (spectrum of run 949's walker rule; it imports
`walk949.py` from an absolute sandbox path, change it to `../run949`), `run976` (static constant of that rule
squared), `run977`, `run978` (its moving point and spread sources).

Not reproduced here: run 205's original walker simulation (only its notes survive in `run205`).
