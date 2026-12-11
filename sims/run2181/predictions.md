# run2181: predictions (closed before run.py was written and before any count was taken from the gamma file)

Searched first (`registry.py find`, `seen.py`): 'B(E2)' 0, 'Weisskopf' (CRY-439 only: Wigner-Weisskopf named as not done),
'multipolarity' 0, 'first 2+' (two lines in run 2172, naming it as a test not done), 'isoscalar' (two lines in run 2177),
'effective charge' 0, 'mirror transitions' 0. Nothing on file about measured gamma transitions, B(E2), mirror
transitions or the E1 isospin rule. Built on CRY-1919, CRY-1920, CRY-1925, CRY-1926, CRY-1932, CRY-1933, CRY-1936,
CRY-1940, runs 2169, 2172, 2174, 2177, 2179, 2180. Only the header and three rows of each data file were seen.

Textbook expectations are FROM MEMORY and marked so. 'I do not know' is said where it is so.

## Part A (measured)
A1. Firm multipolarities: E2 the most numerous single label, then M1, then E1; mixed M1+E2 comparable to M1.
    Fewer than half of the 299,105 rows carry any multipolarity. I do not know the counts.
    Even-even: E(2+_1) median at closures (N or Z in 2, 8, 20, 28, 50, 82, 126) above 1 MeV, mid-shell (neither magic)
    below 0.5 MeV; B(E2; 2+_1 -> 0+_1) in Weisskopf units: median below 10 at closures, above 30 elsewhere;
    R42 median below 2 at closures and above 2.5 elsewhere. Doubly magic: E(2+) highest of all (several MeV).
A2a. 0+ -> 0+ rows: a few hundred are listed, labelled E0 (conversion electrons or pairs listed in the gamma table);
    none with a firm E1, M1 or E2 label.
A2b. Share of E1 among firm labels falls with A (A <= 16 highest); share of E2 rises with A; M1 largest in A <= 16.
A2c. Mirror pairs, ratio r = B(proton-rich member) / B(neutron-rich member), same A, same (J^pi, order) at both ends:
    reading I (bare charge: only proton roots shed) predicts r far from 1: for a transition carried by the odd
    nucleon r = infinity or 0, for a cluster r = M_p^2 / M_n^2 (M_p, M_n the proton and neutron parts), spread over
    orders of magnitude; reading II (the places' directions, blind to charge) predicts r = 1 exactly; the textbook
    (effective charges about 1.5 and 0.5) predicts r within a factor of about 3 of 1, up to 9 for a pure
    single-nucleon E2. Prediction for the table: median r for E2 between 0.5 and 2, most pairs within a factor 3, a
    few beyond; not exactly 1. So: closer to II than to bare I, exactly neither. Fewer than 100 E2 pairs.
    M1 and E1 mirror pairs: E1 near equal (textbook: equal for pure isospin), M1 within a factor of a few. Reading
    II as it stands predicts equality for all three.
A2d. E1 in N = Z: median B(E1) in N = Z nuclei lower than in N != Z neighbours of A <= 60 by a factor of 10 or more
    (textbook: forbidden between T = 0 states). Reading I on the structure: Qdir = s5/6 + c/2; the s5 part gives
    every nucleon root the same Y = 1/2, so its sum over a cluster is A/2 and a one-body change of it is zero: only
    the c part (T3, opposite on proton and neutron roots) can act in a dipole. That is an isovector operator, so
    reading I gives the textbook's rule (suppressed in N = Z between states of equal symmetry under the kind
    exchange). Reading II (blind to charge = isoscalar) gives NO preference of N != Z over N = Z; and an isoscalar
    dipole is the motion of the whole, so by the textbook II would give no E1 at all. Ratio form:
    I: B(E1; N = Z, T = 0 -> 0) / B(E1; N != Z) << 1;  II: = 1.

## Part B (structure, five places)
B3. With n_k = sum over members <a, P_k>: sum_k n_k = 0 and sum_k n_k^2 = |S|^2 - (3/10) A^2 - (1/2)(N - Z)^2 (by
    hand: the P_k are a tight frame of the places' block; the Y and T3 parts are fixed by A and N - Z). So candidate
    (ii) is candidate (i) again: D|n|^2 = D|S|^2 for every mover step. One mover (h_i - h_j) on member a changes n
    by +1 at i and -1 at j. Reading II's moment (displacement on the ring, 1 or 2 steps) is the same for proton and
    neutron roots; reading I's is zero for neutron roots: so under I the allowed steps are the fraction Z/A of all
    steps (exactly: 6Z of 6A member-steps). Distinct levels by |S|^2 as run 2172 (Li-7 11, Be-8 12); by holes
    C-12 = Be-8, O-16 = He-4, C-13 and N-13 = Li-7 and Be-7. Orbit pairs joined by one mover: hundreds to thousands.
    Measured gammas among bound levels (from memory): Li-7 1, Be-7 1, Li-8 1, C-12 1, O-16 about 5, B-10 about 8.
    Prediction: the structure overcounts under BOTH readings by one to three orders; the count does not decide.
    In N = Z nuclei with the kind exchange in the group, I and II connect the same pairs of orbits (do not know;
    guess yes). For Li-7 against Be-7 the structure's own mirror ratio under I (proton steps against neutron steps
    between the same pair of orbits) is spread: 0 and infinity occur. I do not know its median.
B4. Verdict expected: mirrors say 'not bare I'; N = Z E1 says 'not II'. Expected: NEITHER as stated; the data ask
    for I with a neutron share (effective charges), which the structure does not have on file.
B5. A like pair on disjoint slots, p_S + p_T = h_e + c, has n_k = delta_ke - 1/5: NOT zero, so NOT a scalar under
    S5 (it is fixed by the S4 of the other four places: the vector of one place). pp + nn at one e: n = 2 (delta_ke
    - 1/5), not a scalar either. n = 0 needs every place covered equally: 3A/5 whole, so 5 | A (Ne-20 all 20 roots;
    a ring of five slots). PREDICTION: FAILS as a 0+ in the sense 'S5 scalar' for A <= 8.
    Breaking an isolated pair by one mover: the members then share one place, product 0 -> 1, D|S|^2 = +2. In a
    cluster D|S|^2 = 2 <S - a, m>. I do not know whether the least pair-breaking D|S|^2 from the lowest paired
    level tracks E(2+_1); guess: it does NOT peak at Z or N = 2, 8 in an exact way (a sum label has ignored the
    closures so far: CRY-1910, CRY-1926). Guess for the table: the label is 2 or 0 nearly everywhere.
