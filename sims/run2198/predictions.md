# Run 2198: predictions (written before any computation, 9 Dec)



Searched first (registry.py find, seen.py; two rounds of words): Madelung (only Madelung *constants* of lattice sums:
CRY-404, CRY-452, CRY-1246), noble gas 0, fish-eye 0, Demkov 0, periodic table 0 records (notes: DECK-PLAN, the named
gaps list: "the periodic table ... far"), aufbau 0, electron shells 0, n + l 0 (two unrelated hits), Janet 0,
shell closures: HL-44, CRY-1868, CRY-1974 (nuclear only). No record has the noble-gas closures, Madelung's rule, the
fish-eye or Demkov-Ostrovsky. Read: runs 2195, 2196, 2197; CRY-1868, 1883, 1987-1997.

Textbook items from memory, flagged: noble gases Z = 2, 10, 18, 36, 54, 86, 118; Madelung's rule (n + l, then n);
Maxwell's fish-eye n(r) = n0/(1 + r^2/R^2); Demkov-Ostrovsky (about 1971-72) n + l degeneracy at zero energy for a
generalised fish-eye.

## (1) The count
P1. Orbitals (n, l) grouped by k = n + l: l = 0 .. floor((k-1)/2), so the group has sum (2l+1) = ceil(k/2)^2 orbital
    states: 1, 1, 4, 4, 9, 9, 16, 16; with spin 2, 2, 8, 8, 18, 18, 32, 32. The cumulative of whole groups is
    2, 4, 12, 20, 38, 56, 88, 120 = He and the alkaline earths (Be, Mg, Ca, Sr, Ba, Ra, and 120), NOT the noble gases.
P2. Noble gases: period p = the s orbital of group p plus the l >= 1 orbitals of group p + 1; size
    2 ceil((p+1)/2)^2 = 2, 8, 8, 18, 18, 32, 32; closure Z_noble(P) = A(P+1) - 2 (A = alkaline-earth closure).
    Closed forms: P = 2m - 1: 2m(m+1)(2m+1)/3 - 2; P = 2m: 2m(m+1)(2m+1)/3 + 2(m+1)^2 - 2.
    A(2m) = 4 sum_{j<=m} j^2 = 2 x (hydrogen's closure 2 sum n^2): 4, 20, 56, 120 = 2 x (2, 10, 28, 60).
P3. One frame for three: the same (n_r, l) lattice, each orbital 2l + 1 states, graded by g = a n_r + b l:
    (a,b) = (1,1) hydrogen (g = n - 1, every square once), (2,1) the oscillator (g = N, alternate squares in the
    cumulative), (1,2) Madelung (g = n + l - 1, every square twice). The spin-orbit series is not a linear grading of
    (n_r, l): it needs j (stretched states n_r = 0, j = l + 1/2 at G = l, all others at G = 2 n_r + l + 1).
    Expected: all exact.

## (2) The fish-eye
P4. Maxwell's own fish-eye (3D, E = 0, U = -lambda R^2/(r^2 + R^2)^2) gives zero-energy states at lambda = 4N^2 - 1
    with N = n_r + l + 1: hydrogen's grouping n, n^2 states, NOT n + l. Reason: it is the conformal Laplacian of
    S^3 (stereographic). So the brief's "fish-eye gives Madelung" holds only for a generalised fish-eye.
P5. In Mercator's coordinate t = ln(r/R) the zero-energy radial equation for U = -lambda/(r^2 ((r/R)^mu + (R/r)^mu)^2)
    becomes the Poschl-Teller well w'' + [lambda/(4 cosh^2 mu t) - (l + 1/2)^2] w = 0, and the sech^2 is the modem's
    cos^2 theta = 4 alpha omega. Zero-energy states at lambda = 4 mu^2 s(s+1), s = n_r + (l + 1/2)/mu.
    mu = 1: s = n - 1/2. mu = 1/2: U = -lambda R/(r (r + R)^2) (Coulomb near 0, 1/r^3 far), s = n + l,
    lambda = (n+l)(n+l+1): Madelung's grouping with ceil(k/2)^2 per group.
P6. The mu = 1/2 problem is the 4D Maxwell fish-eye pulled back by the chronon's KS square r = |q|^2 (run 2196):
    4|q|^2 U(|q|^2) = 4 lambda R/(|q|^2 + R)^2, exact at E = 0 only. Its states are the fibre-neutral harmonics of
    degree K = n + l - 1 on S^4; the doubling of the squares comes from the chronon's square doubling the angular
    degree (L_4 = 2l): degree K gives l <= floor(K/2).
P7. "Same sphere?": the mu = 1 fish-eye is Fock's S^3 read in position space (u = tanh ln(r/R), the same harmonics,
    conformal weight 1/2 instead of Fock's 2: phi_Fock = Omega^(3/2) u_fisheye). The Madelung (mu = 1/2) sphere is
    NOT Fock's: it is S^4, one dimension up, expected to be the same S^4 as run 2197's C3 (quaternionic Hopf of a pair,
    fifth coordinate u = tanh ln|y|).
P8. (side, exact) Threshold slopes dE/dlambda at lambda = k(k+1): zero for s (not normalisable at E = 0, 1/r^3 tail),
    nonzero for l >= 1; guess: |slope| grows with l, so within a group high l binds first and s last
    (Madelung's second rule "then by n"). Confidence low (50 %).

## (3) The chronon pair
P9. In D^j(chi1) D^j(chi2)^dag (j = (n-1)/2) the orbital l comes with c = 2j - l contractions between chi1's and
    chi2's spinor indices: n_r = c. Then n - 1 = l + c, n + l - 1 = 2l + c (free indices 2l count once each, a
    contracted pair once), the oscillator's N = l + 2c. The degree of the Fock harmonic in xi_4 = <chi1, chi2> is c.
    A reading, but the counting identities are exact.

## What would count as a miss
P4 giving n + l for Maxwell's own fish-eye; P5's lambda off; the KS pull-back failing; the noble-gas formula not
matching the target list.
