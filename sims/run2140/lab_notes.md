# run2140: is there a kernel K_θ(y, x) in the records? (plate plan, phase 2; a records search, 7 Dec)

Question (notes/PLATE-PLAN.md, phase 2): the plan writes the modem's projection as
I_θ(y) = Σ_x K_θ(y, x) · ψ_t(x), ψ_t(x) ∈ R^240 a pixel of a flat plate of E8s (x ∈ Z²), y a point of what the observer
sees, θ the observer's angle to the plate. Is such a kernel, or a rule from which it follows with nothing added, anywhere
in the records? Nothing is invented here. Written only inside sims/run2140; registry, MAP, notes and git untouched.

## Searched first (every command and word set)

`.venv/bin/python scripts/registry.py find <words>` with: `kernel`; `projector position`; `Mercator`;
`observer angle view`; `tilt frame`; `simultaneity`; `stereographic`; `Radon`; `Fourier slice`; `hologram`; `screen`;
`boost link`.
`.venv/bin/python scripts/seen.py <words>` with: `kernel`; `projector`; `Mercator`; `observer angle`; `tiltable frame`;
`simultaneity`; `stereographic`; `hologram`; `parallax`; `view at an angle`.
A regex sweep of every record (title + statement + open) in registry/results/*.jsonl for: pixel; through the
wall/modem/hinge; aim; address; boost of/on links; Doppler; aberration; screen; projector; at an angle; Fourier;
observer's view / point of view; parallel view; shear; level as position/depth/height; depth.
grep: `tilt`, `frame of the move`, `tiltable`, `tilted frame`, `oblique` (registry, notes/*.md, PREMISES.md);
`projector`, `K_θ`, `K_theta` (notes/BOXES.md, notes/lab_notes.md); `modem|projection|Mercator`
(paper/article.tex, notes/GLOSSARY.md, PREMISES.md); `pulling angle`, `exp(exp` (notes, sims/night*, Attach).
Read in full: notes/PLATE-PLAN.md; sims/run2138/lab_notes.md; spine/the-hinge.md; spine/observer-angle.md;
paper/article.tex lines 266 to 349 (frames, the modem); SPINE-INDEX.md block "The map at the modem" (all 33
titles); the headers of src/python/physics/hinge.py, src/python/physics/frame.py, src/python/physics/tick.py, src/python/physics/spacetime.py; notes/frame-dossier.md (F1 to F7);
notes/tower-two-e8s-2026-11-26.md (the tilt runs); notes/batch20/SEEDS.md lines 23 to 48; sims/run1291/lab_notes.md (tilt);
notes/lab_notes.md 3576 to 3600 (frame of the move); Physics/Counts/PullingTheCoil.lean (header, definitions).
Records read (statement and open note): CRY-1811, CRY-1810, CRY-1281, 1312, 1314, 1316, 1317, 1329, 1341, 1280, 1300,
1287, 1508, 1510, 1553, 1556, 1583 to 1585 (via the spine), 1501, 1469, 1750, 1512, 1515, 1520, 1611, 1057, 1058, 1022,
1024, 1065, 1657, 1656, 1572, 1577, 1579, 1619, 1435, 1466, 1467, 1171, 1795, 1352, 1374, 1426, 1348, 034, 129, 185,
208, 223, 531, 532, 556; BOT-119, 125 to 134, 247, 258, 276, 277, 402, 403, 171; WAL-122, WAL-194; EIN-108, EIN-109;
COS-024; BOD-039.

Found before anything else: **CRY-1811 (run 2138, today) already states "no record defines a projection I_θ(y) = Σ_x
K_θ(y, x) ψ(x)"**. This run is a second, wider read of the same question; it confirms that sentence and adds six records
run 2138 did not list (below).

## Tested

(a) Each record: is its map pointwise (a function of the shares, counts or root at one place) or does it carry data from
one position to another, and does an angle enter? (b) One exact table (angles.py): for the 240 roots the day counts
(E, Q), u = (Q − E)/30, θ = arcsin u, φ = artanh u, the day sum f, the frame (f(C4^i α))_i, its vector
v = Σ f_i n_i, own time T = Σ f_i, space part s = Σ f_i t_i (t_i the tetrahedron, t_i·t_j = −1/4, |t_i|² = 3/4),
|s|² = Σ f_i² − T²/4, ⟨v, v⟩ = |s|² − (3/4)T², speed² = |s|²/((3/4)T²) (a null link = 1); and whether θ is tied to
the frame's speed or direction.

## Predicted

Coordinator's prediction, verbatim: "No K_theta(y,x) in the records: the modem's maps on file are pointwise in the
shares at one place."
Mine, before running angles.py: seven classes of counts with u = 1, 1/3, 1/15, 0, −1/15, −1/5, −3/5 (CRY-1589); no
exact relation between a root's θ and its frame's speed or direction (the frame is made of four day sums, θ of one
day's unsigned counts).

## Results

**Plain answer: no.** No record gives K_θ(y, x) for the plate, and no record gives a rule that takes machine-side data
at one position and puts it at another observer-side position depending on the observer's angle. The modem's own maps
(HL-35, HL-03, HL-32) are pointwise. But the second half of the prediction is too narrow as a statement about the
records: six things on file are not pointwise in the shares. None is the modem's projection of a plate; they are the
pieces (next section).

Record by record (P = pointwise; N = not pointwise; decisive sentence quoted):

| record | formula | kind | decisive sentence |
|---|---|---|---|
| CRY-1281, 1312 (Lean) | u = ω − α = sin θ = tanh φ, cos θ = sech φ = 2√(αω), N = e^(−2φ), θ = 2λ − π/2 | P | "a Hinge is two positive reals alpha, omega adding to one; the half angle lambda, circle angle theta, height phi and clock N are functions of it" |
| CRY-1583, 1584, 1585 (Lean) | step (1, u); 1 − u = 2α, 1 + u = 2ω; from whole counts and back | P | spine/the-hinge.md: "The step (1, u) is a vector on a plane of its own; it is not a vector of these lattices [CRY-1585]." |
| CRY-1314 (Lean) | stereoNorth(θ, β) = exp(φ + iβ); sec²θ = cosh²φ = 1/(4αω) | P in the shares; **N as a chart**: a point map (φ, β) ↔ (θ, β) | "Not shown: that beta (the longitude) is ... anything in the model (a second angle is supplied, not derived ...); that the model's space is a sphere." |
| CRY-1341 | sec²θ · N = 1/ψ² | P | "Not shown: any physical use of the Mercator stretch (the circle is one-dimensional until a second angle is supplied)." |
| CRY-1508, 1510 | (E, Q) per root, 7 classes; n = 9 + 30s² + (455/2)s⁴ + …, s = iθ or η | P | "Mercator's functions of the shares do not [come out of it] (the continuation is angle to rapidity, theta to i eta)"; "a root's counts are not its coordinates there" |
| CRY-1556 | g_t = f/30 + a₂(−1)^t + a₃cos(2πt/3 + c₃) + …; φ = κ n(t), N(t) = e^(−2κn(t)) | P (one root's level in time) | "nothing here fixes one unit of level in height" |
| BOT-126 (adopted), HL-03 | ΔΦ = αω = (1 − u²)/4 a tick; Φ_T = Σ_t α_t ω_t | P | "it moves on by the share of ticks times the share of bits at that place"; spine: "no theorem or run of the section 'The map at the modem' uses the advance αω a tick" |
| CRY-1348, CRY-034 | α + nδ ↦ α | P (forgets the level) | "every fibre of v -> its E8 part is Z" |
| CRY-1512, 1515, 1520, 1611 | v(α) = Σ_i f(C4^i α) n_i; ⟨v, v⟩ = −(3/4)T² + 5 | P (one root to one vector of E12's complement) | CRY-1512: "A frame read on the links: v(alpha) = sum_i f_i n_i" (no place enters) |
| CRY-531, 532 | ⟨n_i, n_j⟩ = −1 + δ_ij; space parts ½(±1, ±1, ±1) | a lattice, no map | "Nothing here is about amounts or dynamics." |
| CRY-1435, 1466, 1467 | (F, F − p c₁, …) = (A + x, A + y, A − x, A − y); colour = (p₁, p₃), T₃ = p₂/2 | P (root to three numbers) | CRY-1466: "the first three products ARE colour and weak isospin" |
| CRY-1171 | shares (1/3, 2/3) on rings of nine; phase 3φ a generation | P | "a rule put in, the same as before, now with a place" |
| CRY-1795 | h = (3U/8) Σ_i D_i⁴ n_i n_i + Uη, D = 1/(γ(1 − V·ŝ_i)) | weights by direction and velocity, at one place | "why the fourth power ... is not derived" |
| run 2133 (check_projection) | orthogonal projection of an E8 root on E12's complement = 0 | reproduced here, exact, 240 × 4 products | "the E8-to-complement projection is identically zero" |
| **CRY-1316 (Lean) + seed of 5 Dec** | z_λ(w) = exp(e^(iλ) w), w ∈ C | **N: a flat plane to a plane, with an angle** | "lam is not tied to Hinge.lambda anywhere"; "Not shown: that z_lam with lam = Hinge.lambda is the model's pulled coil" |
| **CRY-1280 (lead, we 5 Dec)** | z = exp(w), w = ln r + iθ | **N: the parallel view to the observer's view as Cartesian to polar** | "it is not a result" |
| **CRY-129 (lead), CRY-185, CRY-208 (Lean)** | place β: moved frame {α + ⟨α, β⟩δ}; amount(β) = Σ_α c(α, ⟨α, β⟩) | **N: (root, level) to a place, a sum over roots** | CRY-208: "No still count on the stack's roots can make a field with a source" |
| **CRY-1657, 1057, 1058 (Lean), CRY-1022, 1572** | (a, x) ↦ (a + pθ, x − p n₁), p = ⟨x, δ⟩ − ⟨a, θ⟩; T_j α = Wα + g(α) n_j; T_j³⁰ α = α − f(α) n_j | **N: a root moves along a link; observer side to observer side; no angle** | CRY-1057: "the link terms ... are E12 geometry, a turn applied above the stack and not a tick" |
| **CRY-1374 (by hand), CRY-1426 (computed)** | t′ = t cosh φ_v − (n·x) sinh φ_v | **N: the observer's slice mixes tick and position, by a rapidity** | "Not shown: a tick-by-tick relativity of simultaneity on single events; that the observer's synchronisation is the walk's own" |
| **tower runs 775, 776 (BOT-276, EIN-108, BOT-247; old map)** | "tilt k": foreground node j reads background node k·j on a NOR ring of 57 | **N: a read offset by an integer tilt** | run 1291: "their 'tilt' is a read position k on a ring ... 776 is not a speed"; "Prediction ... not met" |

Corrections to the coordinator's readings: all as stated, with two additions. (1) CRY-1314 is not only a function of the
shares: with the supplied longitude β it is the chart between a flat cylinder and the sphere, a map of points. (2) The
hop (CRY-1657) and the day's shear (CRY-1058) are position-changing rules, but between places of E12's lattice, by a
root's bit or day sum, not by an observer's angle.

### The table (angles.py, out.txt, results.json; exact Fractions, floats only for θ, φ and correlations)

| (E, Q) | roots | u | θ = arcsin u | φ = artanh u | N | day sums f |
|---|---|---|---|---|---|---|
| (0, 30) | 2 | 1 | +90.000° | ∞ | 0 | 0 |
| (10, 20) | 6 | 1/3 | +19.471° | 0.346574 | 1/2 | 0 |
| (14, 16) | 60 | 1/15 | +3.823° | 0.066766 | 7/8 | ±1 |
| (15, 15) | 52 | 0 | 0 | 0 | 1 | ±3 (40), ±5 (12) |
| (16, 14) | 60 | −1/15 | −3.823° | −0.066766 | 8/7 | ±2 |
| (18, 12) | 50 | −1/5 | −11.537° | −0.202733 | 3/2 | 0 (20), ±4 (30) |
| (24, 6) | 10 | −3/5 | −36.870° | −0.693147 | 4 | ±6 |

Σ u = −12 (mean −1/20: the shares 21/40, 19/40 of CRY-1572); 68 roots u > 0, 52 u = 0, 120 u < 0 (CRY-1584's 120).
(E, Q) is a function of |f| for f ≠ 0; at f = 0 three classes.

θ against the frame: **no relation.** None of u → speed², speed² → u, u → |T|, |T| → u, u → |s|², |s|² → u,
(|T|, |s|²) → u, sorted frame → u, ordered frame → u, s → u, |f| → u, u → |f| is a function (largest fan 2 to 10).
Identities tried on the 212 roots with T ≠ 0, |u| < 1: speed² = u² holds for 8 (the trivial u = 0, s = 0), speed² =
1 − u², N, N², ω, α for 0; T/4 = f for 54; T/120 = u for 12. One exact structural fact explains the direction part:
**u(−α) = u(α) for all 240 roots, while v(−α) = −v(α)** (s and T both change sign): the Mercator angle is even, the frame
vector odd. So the Pearson correlation of u with the cosine of s to each link and to each axis is 0 to 1e-16, by
symmetry. Unsigned: u against |cos(s, t₁)| −0.15, against speed +0.29, |u| against speed −0.0003, u against |T| −0.40,
against |f| −0.53 (digits, a guide). Frames: 182 time-like, 56 space-like, 2 zero (all 240 roots; CRY-1515's 96/32 is
the 128 matter roots); 26 distinct non-zero s, 40 roots with s = 0 (run 2138's 27 with zero counted). The four copies'
own u_i: one value for 52 roots; u_i is a function of |f_i| except at f_i = 0; Σ u_i t_i is parallel to s for 72 of 240.

## Candidate pieces and what each needs added

Each is on file; none is a K_θ. "Put-in" = what would have to be added to make it one.

1. **The pulled chart (CRY-1316 Lean; seed, we 5 Dec; CRY-1314; CRY-1280).** z_λ(w) = exp(e^(iλ) w); at λ = 0 it is
   Mercator's chart, exp(φ + iβ) = the stereographic image of the sphere's point (θ, β), sin θ = tanh φ. As a kernel:
   K_λ(z, w) = δ²(z − exp(e^(iλ) w)). The seed's by-hand identity: α = cos²λ, ω = sin²λ gives λ = π/4 + θ/2. Put-ins:
   (a) the plate's Z² read as the flat coordinate w, with a length κ per pixel (no constant is singled out: CRY-1556,
   blank 62); (b) λ read as the observer's angle (the Lean header marks this "[reading]"); (c) the image plane as what
   the observer sees. What it cannot give as it stands: it is one-to-one and blind to the root, so it sums nothing over
   x: a flat picture, no depth, no fragment-shows-the-whole.
2. **A place is a moved frame (CRY-129 lead; CRY-185, CRY-208 Lean).** I(β) = Σ_α c(α, ⟨α, β⟩):
   K(β; α, n) = δ(n, ⟨α, β⟩). This is the only sum on file from machine data (a count on a root at a level) to a place,
   and each term depends on the place through one linear form ⟨α, β⟩, the shape of the plan's "240 directions as
   fringes" (a sum of plane waves). Put-ins: (a) the plate pixel x in place of, or beside, the level n (the stack has one
   direction, the plate two); (b) the observer's point y as β, and the observer's angle (β is a vector of E8's lattice,
   not an angle); (c) CRY-208 must be evaded: a still count read this way has no point source, so the counts must carry
   the day or the place.
3. **The hop and the day's shear (CRY-1657, 1057, 1058 Lean; CRY-1022; CRY-1572).** A root at x goes to x − p n₁ on a
   tick with p = ⟨x, δ⟩ − ⟨a, θ⟩; over a day α ↦ α − f(α) n_j; a label e at place m:
   T_j³⁰(e + m) = (e − ⟨m, n_j⟩b) + (m − [⟨e, B⟩ + 15⟨m, n_j⟩] n_j). As a kernel between observer-side places:
   K(y, x)_α = δ(y − x + f(α) n_j) a day. Put-ins: (a) the plate's Z² as a sublattice of E12's complement (then the
   plate is not below the modem, and four links a pixel would be the four null links: not flat); (b) an angle: none
   enters; which link j stands in its place.
4. **The frame map (CRY-1512, 1515, 1520, 1611).** v(α) = Σ_i f(C4^i α) n_i. Put-in: v read as a displacement or a ray
   from the pixel, K(y, x)_α = δ(y − x − v(α)). Tried in run 2138 as a ray: no parallax. No angle. The table above adds:
   v is odd in α and the modem's angle even, so the two cannot be one function.
5. **The observer's slice (CRY-1374 by hand; CRY-1426 computed; CRY-1352 Lean: a speed v is a Hinge with u = v).**
   t′ = t cosh φ − (n·x) sinh φ with tanh φ = sin θ = v. The only record where an observer's angle (as a speed against
   the synchronous machine chart) moves what is seen across positions: the picture at t′ takes pixel x at tick
   t = (t′ + (n·x) sinh φ)/cosh φ. It acts on the history ψ_t(x), not on one frame. Put-ins: (a) the plate's x as the
   machine chart's space coordinate (the paper: "Below the modem there are ... no position"); (b) a direction n in the
   plate; (c) that the observer's synchronisation is the machine's (open in CRY-1374). It is the textbook Lorentz
   transformation, not a rule of the modem.
6. **The step (1, u) (CRY-1583; HL-35: "one tick of time and u across").** Put-in: across what. The record says it is
   on a plane of its own. The level itself moves by minus the bit a tick, drift −f/30 (CRY-1508, CRY-1556), and
   ω = (f/30)² + r (CRY-1652), so u is not the level's drift.
7. **The level as a height or an angle (CRY-1556).** φ = κ n. Pointwise; put-in: κ, and that depth is the level.
8. **The observer's angle a tick (BOT-126).** ΔΦ = αω at a place. Pointwise; put-in: everything (that Φ is a phase
   weighting a sum over pixels).
9. **Doppler weights on the links (CRY-1795, CRY-1801).** D_i = 1/(γ(1 − V·ŝ_i)), weight D⁴: a velocity-dependent
   weight by direction at one place. Put-in: links of the plate with directions ŝ_i in the observer's space.
10. **The tower's tilted read (runs 775, 776; BOT-276; EIN-108; BOT-247 point 4).** K_k(j, x) = δ(x, k·j mod 57). The
    one literal "read across positions at a tilt" on file. Old map, a sandbox of NOR rings (gates are set aside since
    2 Dec), the tilt a wiring choice, and its own prediction (tilt 0 = light, no beats) was not met.
11. **Three numbers of a root as position (CRY-1435, 1466, 1467).** Root to (A; x, y) or (p₁, p₂, p₃). Pointwise in
    the root; put-in: that these are the observer's y, and how the pixel x enters.

Also on file as a wall: the orthogonal projection of E8 on E12's complement is zero (run 2133; reproduced), so no K is
"the projection" in the lattice's own sense.

## Failed predictions

The coordinator's prediction held in its first half and for the modem's own maps. Its second half, read as a statement
about all records, fails in part: CRY-1316 with CRY-1314 and CRY-1280 (a map of a plane with an angle), CRY-129/185/208
(a sum over roots to a place), CRY-1657/1058 (the hop), CRY-1374/1426 (the tilted slice) and the tower's tilt runs are
not pointwise in the shares. Run 2138's list ("Mercator ... the observer's angle ... the frame map") missed these.
Mine held: seven classes; no relation of θ to the frame.

## Limits

A search of text: a kernel written without any of the words used could be missed. The earlier private drafts were not opened (only the notes that quote them). Lean files were read at header level only
(PullingTheCoil). The table uses the standard order of the nine reflections and src/python/physics/'s turn of four; the frame's T is
known to change with the order (CRY-1515 (4)). Relations were tested as exact functions and nine named identities;
other relations were not searched. Correlations are digits, a guide. No Lean, no run of a plate.

## What is new relative to which record

Relative to CRY-1811 (run 2138): the same answer (no K_θ), now with the records that come nearest listed and what each
would need: CRY-1316 with the seed of 5 Dec (the one angle-dependent map of a flat plane on file), CRY-129/185/208 (the
one sum from the stack to a place, with its Lean no-source theorem), CRY-1374/1426 (the tilted slice), CRY-1657/1058
(the hop as transport), and the tower's tilt k. Relative to CRY-1589 and CRY-1508 (the seven classes): the classes as
Mercator angles in one table beside the frame; u(−α) = u(α) against v(−α) = −v(α), so the modem's angle of a root and its
frame vector are not functions of each other (not found stated in CRY-1501, 1512, 1515, 1750). Reproduced: CRY-1589's
seven u and N; CRY-1572's mean u = −1/20; run 2133's zero projection; run 2138's count of directions.

Slip: the first run printed "(E, Q) is a function of |f|: False" with a wrong gloss; it is a function for f ≠ 0 and
three classes share f = 0; the line was corrected and the script re-run.
