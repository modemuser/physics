# Run 1802: what E8's own bracket says when two labelled things meet (the electron family)

Exploration (the working rules, "Exploring"): a lead, not a result. Pure root arithmetic over the tower's 240 roots; exact (Fractions).
Files: run.py, results.json, lab_notes.md. Reuses tower/e8.py, tower/charges.py, tower/sixteen.py (names, mass pairing),
sims/run1369 (labels, copies of the sixteen) and sims/run1778/structure.py (carriers between copies, copy labels).

## Searched first
- `registry.py find coroot photon direction Cartan`; `seen.py annihilation root opposite wire`; `registry.py find vertex bracket structure constants`
  (+ seen.py on the same). Hits that matter: CRY-298 (run 1516: w_T3^2 = 1/2, w_Y^2 = 5/6, w_Q^2 = 4/3, 3/8, Z = T3 - 3/8 Q, w_Z^2 = 5/16,
  textbook); CRY-213 (run 1369 labels; room = the 4 wires outside the forces); CRY-234 (charge blind to 46 roots); CRY-153 (Lean, Pair-creation
  Fock algebra on r and -r, Cartan charge operators; open); CRY-838 (e1+e2 within M+ is a root exactly when Higgs-shaped); CRY-841 (the
  Higgs-shaped roots on the family triangle: which pair of copies joins u/nu vs d/e); CRY-824/827 (the pairing pi); CRY-859 / run 1791
  (turns, q = <alpha, w_Q>, the E8 tie by Ad(e^{phi H})).
- Not found: the decomposition of H_alpha = coroot of a particle's root into photon / Z / colour / room shares for the 240 roots; the
  full meeting table of {e_L, e^c, -e_L, -e^c} within and across the four copies with labels of each sum; the explicit statement
  "emission of a photon wire leaves the label unchanged, amplitude Q/|Q|" tied to run 1791's turn-source.

## Predictions (written BEFORE computing)
P1. |Q|^2 = 4/3 (CRY-298). Q = T3 + Y as vectors, T3 vector = (1/2) node 2 (a root), Y blind to colour and weak.
P2. Photon share of the squared length 2: Q(alpha)^2/|Q|^2/2 = 3/8 (Q=1), 1/6 (2/3), 1/24 (1/3), 0 for Q=0, 1/2 for 4/3.
P3. Squared components (adding to 2), with Z = T3 - (3/8)Q, |Z|^2 = 5/16:
    e_L: photon 3/4, Z 1/20, colour 0, rest 6/5.   nu_L: photon 0, Z 4/5, colour 0, rest 6/5.
    e^c: photon 3/4, Z 9/20, colour 0, rest 4/5.   nu^c: all 2 in rest (a room root).   Quarks: colour 2/3 each.
P4. The photon component is Q(alpha)/|Q| for all 240 roots (a tautology of the definition Q(alpha) = <alpha, Qvec>; not a test); the "rest" is the room's
    4 wires (orthogonal complement of the SM's four; room roots span it).
P5. W: e_L + n2 and nu_L - n2 are... one of e_L +- n2 is nu_L, exactly, in every copy; e^c inert (no root sum); quarks: u_L <-> d_L.
P6. Meetings: e_L + e_L (same copy) norm 8, no. e_L + e^c in one copy: not a root (the weight s4 e4, CRY-827). Across copies a Higgs-shaped
    root for some pairs (CRY-838/841), none for others; gauge roots (W, colour) appear only from pairs like e_L + (-nu_L) or particle + conjugate member of the same copy.
P7. Electron + positron (e_L, -e_L): sum 0; bracket in the Cartan with shares 3/8 photon, 1/40 Z, 3/5 rest (of 2: 3/4, 1/20, 6/5).

## Results (computed, exact; `.venv/bin/python sims/run1802/run.py`, output in output.txt, numbers in results.json)
Labels are put in throughout; everything below is root arithmetic (exact) unless marked.
1. Vectors (exact): Q = T3 + Y with T3 = n2/2 (a root halved), Y blind to n1, n2, n3, T3.Y = 0, |T3|^2 = 1/2, |Y|^2 = 5/6, |Q|^2 = 4/3,
   Z = T3 - (3/8) Q, |Z|^2 = 5/16, Z.Q = 0 (the CRY-298 numbers, reproduced). The 20 neutral (room) roots span exactly the orthogonal complement
   of colour plane + T3 + Y (rank 4 + 4 = 8). So for every one of the 240 roots, with the coroot H_alpha = alpha:
   2 = Q(alpha)^2/|Q|^2 + <alpha,Z>^2/|Z|^2 + (colour plane part) + (room part), exact.
   Squared components (photon, Z, colour, room):  e_L (3/4, 1/20, 0, 6/5);  e^c (3/4, 9/20, 0, 4/5);  nu_L (0, 4/5, 0, 6/5);  nu^c (0, 0, 0, 2);
   u (1/3, 1/5, 2/3, 4/5);  d (1/12, 9/20, 2/3, 4/5). The same in all four copies. Photon share of the 2 (= Q^2/|Q|^2/2): charge 1: 3/8; 2/3: 1/6; 1/3: 1/24; 4/3: 2/3.
   Photon component = Q(alpha)/|Q| for all 240: an identity of the definition (Q(alpha) := <alpha, Qvec>), not a test. The W roots (Q=+-1, Y=0) have (photon 3/4, Z 5/4, 0, 0).
2. Meetings in the electron family (16 roots: e_L, e^c and negatives in each of the four copies; 136 pairs; 48 sums are roots, 8 are zero):
   - Same copy: e_L+e_L (and e^c+e^c) ip +2, norm 8, no. e_L + e^c: ip 0, norm 4 (the weight s4*e4 of CRY-827), not a root. e_L + (-e^c): ip 0, norm 4, not a root. e_L + (-e_L): zero.
   - Across copies i != j: e_L[i] + e_L[j]: ip +1, norm 6, never a root. e_L[i] + e^c[j]: ip -1, always a root: Higgs-shaped (colourless weak doublet, 2T3 = -1, Y = +1/2, Q = 0), storey 7 for the pairs {1,2} and {3,4}, storey 8 otherwise
     (conjugate for -e_L + -e^c). e_L[i] + (-e_L[j]): ip -1, a root, labels all nought (a "room root", the carriers of CRY-253, storeys 7, 8). e_L[i] + (-e^c[j]): ip +1, no.
   - So: the electron meets its own antiparticle of a DIFFERENT copy through a neutral family-changing root, its mass partner of a different copy through a Higgs-shaped root, never its own kind; no gauge root (W, colour) arises from the electron family alone.
   - Gauge roots come from other pairings: e_L + (-nu_L) = -n2 (W), e_L + [leptoquark (3,2)_{5/6}] = d^c (3 roots) and e_L + [colour triplet, T3 0, Y 2/3] = d, u^c, etc.
3. Emission, [H, E_alpha] = alpha(H) E_alpha: with H = Q/|Q|, alpha(H) = Q(alpha)/|Q| = -sqrt(3)/2 for e_L (squared 3/4), +sqrt(3)/2 for e^c, 0 for nu. Run 1791 uses q = <alpha, w_Q> = Q(alpha) with w_Q of square 4/3 on the slots: the SAME vector;
   its turn per step is phi*Q(alpha) for the torus exp(phi*w_Q). With a unit photon wire the coupling is Q(alpha)/|Q|, so a normalisation phi_unit = |Q| phi = (2/sqrt 3) phi is all that separates them: the unit of charge (CRY-859's "one stiffness") absorbs it.
4. W: roots +-n2 (Q = +-1, Y = 0). e_L + n2 = nu_L, nu_L - n2 = e_L exactly, in all four copies and for all colours u <-> d; e_L - n2 is not a root. e^c, nu^c, u^c, d^c (all the conjugates) are inert under both. Exact.

## Failed predictions
- P6: I guessed the sum of two same members across copies might be Higgs-shaped. No: e_L[i] + e_L[j] has ip +1, norm 6, never a root. The Higgs-shaped roots come from e_L with e^c of another copy only.
- P5 (worded loosely: "one of e_L +- n2 is nu_L"): holds with + n2 only.
All numerical predictions P1 to P4, P7 held exactly.

## Slips
- First pass printed the colour share as a float-derived fraction (integer division by a Fraction determinant missed): fixed by wrapping the determinant in Fraction.
- An assert with "or True" was left in an earlier draft; removed (it tested nothing). The orthogonality asserts that remain are real.

## What is new and what was on record
On record: |Q|^2 = 4/3, 3/8, Z = T3 - 3/8 Q (CRY-298), room = 4 wires (CRY-213), Higgs-shaped sums of members (CRY-838, CRY-841), the Fock pair e^-e^+ (CRY-153).
New here: the full split of every coroot into photon, Z, colour, room (census above); the electron's numbers; the meeting table with labels of each sum (neutral roots between a particle and the antiparticle of another copy);
the tie of the unit photon wire to run 1791's turn.

## Limits
- Which of e_L, -e_L is "the electron" and which "positron" is a convention; -e_L is the CPT mirror in the mirror copy, e^c is the left-handed positron in the same copy; both are shown.
- The Z direction used is the Killing-orthogonal one (the GUT point, sin^2 = 3/8); the physical Z mixes at another angle; that is a choice of direction, not part of E8 here.
- Structure constants N_{a,b} = +-1 whenever a + b is a root (simply laced) and 0 otherwise: ALL statements about which sums exist are exact and sign free. Signs would matter for interference (the sign of amplitudes: attraction vs repulsion), not computed.
- "Annihilation to a photon" is only the statement that [E_a, E_-a] = H_a lies in the Cartan with photon share 3/8 of |H|^2 (electron); it says nothing yet about rates, nor how the walker uses it.
- Nothing here moves in space-time; the walker still carries no E8 label.
