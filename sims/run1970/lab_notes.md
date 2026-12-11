# Run 1970: the rule by which a body gives off light (7 Dec 2026)

**Asked:** "if an electron has too much energy, it sheds some of it to fill its lower shells, and it emits photons. What does it mean in our framework? And then take that answer and put it into hard math."

**Searched first.** CRY-1631 (a free body gives off no light: the SAME body before and after; Compton exact), CRY-1613 (one day on one link is null: light), CRY-1703 (run 1969: scattering exchanges two day sums), CRY-1611 (ladders), CRY-1468 (the four copies differ by one in day sum). Not on file: a body that changes when it gives off one frame.

**The answer in the framework.** A body is four days on four links, v = Σ f_i n_i. Light is one day on one link, c n_j. A body with too much has one day sum too large on one link; it sheds the excess as a lone χ on that link and is the lighter body that is left: v_A = v_B + c n_j.

**The mathematics (Lean, `Physics/Matter/ABodyGivesOffAFrame.lean`, built, standard axioms).** With ⟨n_i, n_i⟩ = 0, ⟨n_i, n_j⟩ = −1, m² = −⟨v, v⟩, T = Σ f_i, p_j = T − f_j:
- ⟨c n_j, c n_j⟩ = 0; ⟨v, c n_j⟩ = −c p_j;
- m_A² − m_B² = 2 c p_j = −2⟨v_A, c n_j⟩; with ω = −⟨v_A, k⟩/m_A this is m_A² − m_B² = 2 m_A ω, the relation for a body at rest that gives off light and recoils;
- lighter after ⟺ c p_j > 0; mass unchanged ⟺ c = 0 or p_j = 0 (CRY-1631's case);
- a ladder F, F+1, F+2, F+3 has 4m² = 3T² − 20, T = 4F + 6; raising its first day sum by 4 gives the ladder of F + 1 turned: shedding 4 lowers T by 4.

**Computed (run.py, exact, all 240 roots, the turn of four in the standard order).**
- 182 frames are time-like, 56 space-like, 2 zero.
- 608 ordered pairs of root frames differ on exactly one link, always by c = ±4; the identity holds on all.
- 144 sheddings between two time-like frames, 36 on each link, c with the sign of T. Levels: |T| = 18 → 14 → 10 → 6 with m² = 238 → 142 → 70 → 22, and 8 → 4 with m² = 40 → 8, 44 → 4.
- In 52 of the 144 the body keeps its kind, charge and colour (d^c, dbar, u^c, ubar, Q, Qbar): what is shed carries no charge. In 92 the charge changes (by ±1, ±1/3, ±2/3) or the kind does.
- 94 time-like frames can shed nothing (ground states); the longest chain has three steps, e.g. (−6, −5, −4, −3) → (−2, −5, −4, −3) → (−2, −1, −4, −3) → (−2, −1, 0, −3).
- The two roots of a shedding have product 0 (448 pairs) or −1 (160): never +1, so their difference is never a root.

**Predictions.** P1 held (now a theorem). P2 FAILED: I guessed none between two roots of the same kind; 104 of the 144 are between roots of one kind. P3 held (the difference is never a root). P4 (bodies of two roots) was not run. P5 held (94 ground states, chains of at most three).

**Limits.** The frame is taken with the turn of four of the standard order; the labels are the tick's own: two frames of reference, as in CRY-1512. Single roots only: no bound pair (the atom's shells are run 1964's walk, with a given field). The frame given off, 4 n_j, is not shown to be a root's own day (a root with day sum 4 exists: 15 of them). No rate. ω is defined, not measured. 92 of the sheddings change charge: these are not light as it is seen; what tells the 52 from the 92 is open.
