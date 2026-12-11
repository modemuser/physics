# Run 1330: predictions, written before the first real run

Searched first: registry find "hand slab doubler Wilson" / "absorbing wall marks"; seen.py "face marks hand", "doubler slab"; read MAT-119 to MAT-124, WAL-133, run 1441, run 1283 (lib.py, helpers.py), notes/nuts/fixed-order-2026-11-28.md, second-read-top-down-matter.json (next test), second-read-fixed-order.json (exact symmetry T).

Hand = the map's operators of run 1283: Gamma (exchange of the two chi in the symmetric frame) and Sn (spin along the face normal), and the face cone's winding s = Tr(Omega Gamma)/2. Marking = a plane on which every arriving amplitude is removed after each tick (WAL-133, put in by hand). Survives = norm squared left of a bound face mode after T = 30 and T = 120 ticks, "survives" when >= 0.5 at both.

## Withdrawn (coordinator's hostile read of fixed order found T)
W1 (mine, from the brief): normal to a body diagonal a difference appears between particle and doubler. WITHDRAWN for equal flip angles on both sides: T = inversion about a point of the wall x i^(x+y+z) x (j, -j) is an exact symmetry carrying particle to doubler. Kept visible here, not erased.

## Now predicted
P1 Normal to z (axis), any absorber plane: particle and doubler survive exactly alike, because G (i^(x+y+z), reflect y) commutes with a plane absorber and carries (kx,ky) to (kx+pi/2, pi/2-ky). Survival equal to 1e-9.
P2 Face geometry normal to (1,1,1), equal angles: T maps the absorber plane lo-1 to lo. So survival of particle modes with the absorber on plane lo-1 equals survival of doubler modes with the absorber on lo, at the reflected in-plane momentum (exactly k=0 itself). A particle/doubler difference at a FIXED absorber plane is allowed; I expect it to be nonzero (about 1e-3 or more) but I do not know it. If it follows the marking face is open (T exchanges the two sides of a face, not the two faces).
P3 Hand-blind absorber: the survivors are the modes of the unmarked face, whatever their Gamma. Both Gamma signs survive on the unmarked face (pairs (+,+),(-,-) per face, run 1283). The cone winding s is opposite on the two faces (run 1283, z), so the surviving s follows the unmarked face by geometry; swapping which face marks swaps it. Expect the same at the doubler with s reversed.
P4 (b) Diagonal wall with unequal sizes (0.4 outside, -0.7 inside): no symmetry known; I expect the particle-like and doubler-like face modes to differ in energy or speed at a small momentum. The axis control with the same unequal angles: alike (G needs only a flip angle even in y).
P5 Failure condition: if nothing distinguishes them in any geometry I report that plainly.
