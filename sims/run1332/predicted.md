# Run 1332 predicted (written before the first real run)

What: light on a swelling net. The map's own walk for light on a line (what arrives from the left leaves to the
right, what arrives from the right leaves to the left: the n = 2 place rule, no count in it, one link a tick,
exactly). The swelling is PUT IN (not adopted, WAL-116 / WAL-062): new places are made between old ones over time,
evenly spread, at a rate h of the places a tick (net size N(t) = N0 e^{ht}); a made place takes the mean of its
two neighbours' amounts (put in; a variant copies the left neighbour). A source place sends a wave of fixed period
T0 = 20 ticks (wavelength 20 links); a reader place far on reads it by its own ticks. h = 0.001, source to reader
500 places at the start, 3000 initial places, 1000 ticks. Cases: U uniform; W only on the path between source and
reader; O only outside the path; Z only at places where the wave is near a node; C only near a crest; Uc as U but
copying; A links fixed, the budget (every amount) grows alike, e^{h' t}, h' = h/2; F the file's law (light crosses
1/s^2 links a tick, phase per link kept), computed by its formula, not run on the net.

Predictions (mine; the brief's are P1-P4)
P1. One link a tick holds by construction in every case (a crest moves one place a tick in the shift; places made
    ahead of it are crossed one a tick). Observable: the arrival tick of the first crest at the reader equals the
    number of places it crossed, to within 1 tick, and the crest-front distance in links grows by more than one a
    tick only by places made behind it.
P2. Wavelength in links at arrival and period in ticks at the reader both stretch in U and W by
    e^{h (t_arrive - t_send)} per crest (FLRW with light one link a tick, a = N): the check is pointwise per crest,
    within 1%. In O: no stretch (ratio 1.000). In Z and C: the crest-to-crest stretch is the same e^{h age} within
    2% (only the number of places made per wavelength matters, not where), but the shape changes: the share of
    the reader's trace with |R| < 0.2 is larger than a sine's in Z and smaller in C. In Uc: same stretch as U.
P3. Period read at the reader in the reader's own ticks over a body's rest period (fixed, put in at the place:
    the rule has no count in it) equals the same ratio, = N(t_arrive)/N(t_send) in U.
P4. A (links fixed, amounts grow): period in ticks 20.000 and wavelength in links 20.0 at every time (no stretch at
    all); in shares (amount / budget) the amplitude is exactly constant, in raw counts it grows by e^{h' age}.
    The file's redshift is then seen only if the ruler is read in raw counts: lambda_length = lambda_links s^2.
P5. F and U agree on the ratio when the net's places per old link is put equal to s^2 (a = s^2, h = 2h'): the
    file's "1/s^2 links a tick" and the net's "one link a tick, places made" are one statement in two pictures.
    They cannot both be taken at once (that would count the stretch twice). With links fixed nothing stretches.
