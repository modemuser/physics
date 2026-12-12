# Run 2328: the Born rule from E8's own frames
The aim: law_born_rule (borrowed, used by 7 modules: P = |psi|^2), the last borrowed law the electron cloud rests on;
run 2327 found the quarter turn given it.
## Searched
registry 'Born rule', 'squares of sizes', 'Gleason'; seen 'born squares frames additive'. Found: CRY-2041 (run 2223:
the event keeps only p = 2; on a pair of chi a share rule the same on every line and adding to one is g = x, up to the
continuum; a Galois twin sigma survives on discrete reached states, CRY-2030/2039); CRY-096, CRY-461, CRY-627 (Lean,
Physics/Particles/E8DiscreteGleasonBornRule: discrete Gleason on E8's 120 lines, rank 85, nullity 35; Kochen-Specker set
of 11 frames; p = 2 uniqueness for the tick; 'positivity on the 120 lines alone does not force M >= 0'); CRY-777 (Born's
rule at a reading, put in); QUA-086 (a possible Sorkin departure). None of it was in the package.
New here: the Born rule as code (quantum.born), from E8's own frames, with what forces it and what does not, and the
seven modules resting on a found law.
## Slip
B1 and B2 were computed in a first look before these notes were written (expected from CRY-096/627's Lean); B3 was
hoped for (certainty on a line forcing psi psi^T on the 120 lines) and not written down before it failed; B4 was said in
chat before it was run.
## Predicted and found
B1. The tick in orthonormal coordinates keeps only sum x_i^2 among sum |x_i|^p. HELD: orthogonal to 7e-15; one tick
    changes sum |x|^p by +0.243, +0.120, 0, -0.215, -0.475 at p = 1, 1.5, 2, 3, 4.
B2. Discrete Gleason: E8's 120 root lines hold 2025 frames of eight orthogonal lines; the frame sums have rank 85
    (nullity 35, as in Lean); the readings with the same sum over every frame are a space of dimension 36, exactly the
    quadratic forms r^T M r. HELD.
B3. Certainty on a root line psi plus not below nothing on the 120 lines forces M = psi psi^T. FAILED: an LP over the
    36 entries finds departures up to 1/2 (lines 0, 37, 119: 1/2, 1/3, sqrt3/4).
B4. (by hand, after B3) A cross term psi u^T + u psi^T with small u orthogonal to psi passes any finite set of lines,
    since |r . psi| is bounded below there; so adding the lattice's shells narrows the gap without closing it. HELD:
    1/2 (120 lines), 1/(2 sqrt3) = 0.2887 (with 1080 lines of norm 4), sqrt3/10 = 0.1732 (with 3360 of norm 6).
## The answer
The counted stage forces the square: the tick keeps only the sum of squares, and every reading that adds to the same
total over E8's frames is a quadratic form. That the state is read as itself, M = psi psi^T, needs every direction: the
observer's continuum. This is CRY-2041's verdict, reached here from E8's frames instead of the pair of chi.
- Ledger: law_born_rule from borrowed to found (given that a complete set's readings add to one, the first premise);
  new put-in observer_directions_continuous. Borrowed 5 -> 4, found 5 -> 6, put in 17 -> 18. With it law_the_thread
  (run 2327) rests on found laws only.
## Open
The complex structure (the one i, CRY-857) is not used here: Gleason is real on R^8; CRY-096's C^4 form is in Lean.
Frequencies of single outcomes (actualization) are not addressed.
