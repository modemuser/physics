# Run 1362: counts on places. What a shift of the stack moves, and what it cannot carry

28 Nov 2026 (night). Exploration for `notes/nuts/counts-on-places.md`. Exact whole numbers and fractions, `tower/` only. One round. No Lean. Gates not used. Time is given (the day, the tick); nothing here looks for time inside E8.

## Searched first
`registry.py find`: "counts on a shift place" (BOT-119 and many old records; on the new map CRY-050, CRY-121, CRY-123, CRY-126), "projector aims address" (BOT-402, BOT-403, CRY-021), "tilted frame", "expected visits walk never returns", "plane wave ridge", "address history projector days", "moved frame common roots" (none). `seen.py`: "amount at a place shift", "far store leak" (RestOnShifts' own header, MAP), the last five again (none). Found and used: `TopDown/Statics/Green/GreenFunction.lean` already DEFINES the old net's answer G as the expected number of visits of a walker hopping to the eight neighbours with share 1/8, and proves the walk is not sure to return (`Pn_le`). CRY-050 already has "a frame and the frame moved by a shift by a root have 126 roots in common". Not on the map: a place as a moved (tilted) frame; orbits of the shift net on the stack's roots; any statement that counts on the stack's roots cannot give the old field.

## What is tested, and why
The old theorem (`CleanSteady`) puts two counts on a shift β of the net x0 rI + x1 rJ + x2 rK. A shift by β carries the root (α, n) of the stack to (α, n + <α,β>). Tested:
- T1. What one step e = ±rI ±rJ ±rK does to the 240 roots (how many frames each moves).
- T2. Orbits of the net on the stack's roots (and on any nine-vector): are they copies of the net?
- T3. The moved frame: is the image of frame 0 under the shift β, the set {(α, <α,β>)}, closed under its own mirrors; is the flat frame n (all (α, n)), n not 0; are moved frames of different places different; which roots two of them share.
- T4. The projections p(α) = (<α,rI>, <α,rJ>, <α,rK>) of the 240 roots: which lines they lie on.
- T5. The exclusion by hand: any count c on the stack's roots, summed over the moved frame β (S(β) = Σ_α c(α, <α,β>)), is killed by a product D of differences, one for each line of T4, along a net vector at right angles to that line. If so S cannot obey "S less its mean over eight neighbours = Q at one place, nought elsewhere" with Q not nought (D commutes with the mean; D of a single one is not nought). Check D S = 0 exactly on random whole counts, and that D of the single one is not nought.
- T6. The address walk (a guide, the old G's own definition): n_T = Σ_{t ≤ T} p_t for the fair eight-step walk, p_t(x) = Π b_t(x_i) exact. Check n_T − mean n_T = (one at the start) − p_{T+1}; that D n_T is not nought; the size of n_T(0) and of n_T(x)·|x|.

## Predictions (written before the first run)
- P1. For every one of the eight steps e: <α,e> is 0 for 74 roots, ±1 for 54 each, ±2 for 27 each, ±3 for 2 each (by hand: a vector of length 6 is at right angles to an E6 and one more pair).
- P2. Every orbit of the net on the stack's roots is one root or a line of roots (one α, frames in steps); none is a copy of the net. Roots not moved at all: 26 (the place's own pair and the second four's 24). No nine-vector has an orbit that is a copy of the net.
- P3. The moved frame is closed under its own mirrors for every β tried; the flat frame n = 1 is not; all moved frames of the places within two hops are different sets; two moved frames share exactly the roots at right angles to the difference of their shifts; all eight neighbours share 74 with the place, and 26 roots are in every moved frame.
- P4. 13 lines in all (three axes, six face diagonals, four body diagonals), all present; 26 roots project to nought; 16 lie on body diagonals.
- P5. D S = 0 exactly for every random count; D of the single one is not nought.
- P6. The identity holds exactly; D n_T is not nought; n_400(0) about 1.368 (the full sum is about 1.393); n_T(x)·|x| within a fifth of one constant for |x| between 3 and 8 at T = 400 (a guide, not a result).

## Results
One round, `run.py`, output in `results.json`. All exact except the last table (floats, a guide).

- T1. P1 HOLDS. Every one of the eight steps moves 74 roots by no frame, 54 by one up and 54 by one down, 27 by two each way, 2 by three each way. `shift_by` agrees with "frame number plus the pairing" on every root tried.
- T2. P2 HOLDS. A shift changes only the frame number of a root, so an orbit of the net is one α with a row of frame numbers: one root (26 roots: the place's own pair and 24 at right angles to it, the second four) or a line. The row goes in steps of one frame for 112 roots (projection types (0,0,1) and (1,1,1)) and of two frames for 102 (types (0,1,1) and (0,0,2)). No orbit is a copy of the net. Any nine-vector at all is moved only along δ (200 random vectors, all eight steps).
- T3. P3 HOLDS. The moved frame {(α, <α,β>)} is closed under its own mirrors (five places tried); the flat frame 1 is not, though all its members are roots of the stack. The 35 places within two hops have 35 different moved frames. Two moved frames share exactly the roots at right angles to the difference of their shifts: 74 with each of the eight neighbours, 126 at old distance squared 4, 84 at 8, 74 at 12; 26 roots are in every one. One root of the stack lies in the moved frames of a whole plane of places (in a box of 91 places: 7, 12 or 10 of them, by frame number).
- T4. P4 HOLDS. 13 lines: the three axes hold 34 roots each (32 and the axis root with its opposite), the six face diagonals 16 each, the four body diagonals 4 each; 26 project to nought. By type: 96 + 6 on axes, 96 on face diagonals, 16 on body diagonals.
- T5. P5 HOLDS. D (13 differences, 386 terms) kills the sum over the moved frame of every random whole count on the stack's roots, at four base places and five counts, and kills each of the eight wire amounts too. D of the single one is not nought.
- T6. The identity n_T − mean n_T = (one at the start) − p_(T+1) holds exactly at T = 12 at six places. D n_8 at the start is −9837861/8388608, not nought. n_400(0) = 1.36785 (predicted about 1.368: holds). **P6's last part FAILED**: n_400(x)·|x| runs from 0.574 at |x| = 3.5 down to 0.429 at 8.5, more than a fifth apart. By hand, not run again: the days after 400 still owe each place about 0.025 visits (the tail of the start's own sum, 1.393 − 1.368), which lifts the far places to about 0.64, near 2/π; the run was too short for the far places, as T must be much more than |x|². Not chased.

## Slips
- `line()` computes a useless first `g` before the gcd; harmless. `first4 = None` is unused.
- T3's closure test was run on five places, not all 35.
- T5 uses differences along doubled vectors so that D stays inside one of the net's four parity classes.

## Limits
- T5 is a check of a hand proof on random counts in a window, not the proof. The proof is short (see the note) and is a box for Lean.
- T6 is the old map's own walk (`TopDown/Statics/Green/GreenFunction.lean`); nothing new is shown about it. That a projector's address hops with fair shares is put in.
- Nothing here says a frame holds counts, which counts, or why eight steps.

