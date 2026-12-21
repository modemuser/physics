# Run 2859: the walk's second copy read every second tick

**Searched first.** ONE-589, ONE-591, ONE-592 (this branch); CRY-611 (the combined tick and its phases).

**Tested, and why.** The lead of ONE-592: theta(k) = omega(2k)/2, so the second copy may be the first walker read
once per two ticks on the net of twice the spacing, not a second particle. The owner: test the lead.

**Predicted before running.** Exact without mass; with mass off by a small term; and even exact, a copy at 2k is a
state of its own at k, so no halving. Held, with one sharpening: the term is of fourth order, so in the far view the
lead holds.

**Results.** In the record (ONE-593).

**Slips.** The massive identity was first written with the wrong sign (+2 sin^2 m sin^2 theta); the eigenvalues read
off the ticks gave a residual of exactly twice the term, and the sign was corrected in the module and the test before
any commit.

**Limits.** Twelve momenta and masses up to 0.7; the far view by one halving.
