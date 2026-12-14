# Run 2544: the Goldstone the W eats, counted on E8's roots; what alpha(0) allows of extra charged states

## Searched first
- `registry.py find` "Higgs doublet": MAT-099, MAT-104 (old map, E6's 27), CRY-156 (open: the 24-doublet census, the
  tree-level no-go for electroweak breaking, a Mexican-hat Hessian with 3 Goldstones as a top-down target), CRY-435,
  CRY-438, CRY-458 (archive of selectors), CRY-1554 (k extra weak-doublet pairs in the running of the weak angle),
  CRY-2090 (six neutral Higgs-shaped pairs; a chiral fourth is excluded by H-135).
- `registry.py find` "Goldstone": MAT-109, MAT-139 (the textbook Goldstone count n^2 - 1), CRY-156.
- `registry.py find` "eaten": CRY-1926 only (nucleon rules, unrelated). "electroweak breaking": MAT-157.
- `registry.py find` "W pair screening", "alpha at zero": none. "fourth family": CRY-562, CRY-654. "charged scalar":
  none of weight.
- `seen.py` "Goldstone eaten": none. "Higgs doublet": the same records in MAP.md and the article's inputs paragraph.
  "fourth family alpha": none.
- The package: run 2343 (`tests/particles/test_higgs.py`): 40 colourless roots with the doublet's charges, 20 L and
  20 Lbar. Run 2539 (`modem/screening.py`, `w_weight`): -21/4 = (2 x (-11/3) + 1 x 1/3)/(4/3), the 2 counted on the
  W roots, the 1 Goldstone taken as the massive W's third helicity. Run 2538: 1/alpha(0) = 137.058 from the hinge's
  128 read at M_Z, against CODATA's 137.036, test tolerance 0.03. H-135 (established.json): a sequential fourth is
  excluded by the Higgs data, state "not evaded".

New here, against run 2539 and CRY-156: the eaten scalar as roots (the W's two roots acting on the doublet roots by
E8's bracket), the census of the 40 roots as complex doublets split into family and Higgs-shaped ones by the ring
place k0 (CRY-2090 names six Higgs-shaped pairs; here they are counted on the current labels), and a bound on extra
light charged states from alpha(0) alone.

## What is tested and why
The 1/3 in -21/4 was the one number of the W's screening still not on a root. If the W's two roots, acting on the
doublet roots through E8's bracket (alpha + beta a root iff <alpha, beta> = -1), carry the neutral component of a
doublet to exactly one charged pair of roots, then the eaten Goldstone is that pair, and its charge trace is a count.
Then: the doublets the roots hold that are not eaten leave charged scalars; alpha(0) has 0.008 of room left; how many
light charged states can there be?

## Predictions (written before computing)
1. There are exactly two W roots, Q = +1 and -1. Each of the 40 doublet roots has exactly one W root that brings it to
   another root, and that root is again a doublet root on the same ring places: 40 links, each joining a neutral root
   (Q = 0) to a charged one (|Q| = 1). 20 neutral, 20 charged (10 with Q = -1, 10 with Q = +1).
2. The 40 roots are 20 pairs of opposite roots (one complex field each), grouped as 10 complex doublets, one per pair
   of ring places. With k0 = 0 set aside, 4 of the 10 are the families' L (places {j, 0}), 6 are Higgs-shaped (both
   places other than 0), matching CRY-2090's six.
3. For any neutral doublet root (a vev direction), the W's two roots carry the pair (+beta0, -beta0) to exactly one
   pair of opposite charged roots: one complex charged scalar per W pair, whatever the doublet. Its Tr Q^2 over the
   two roots is 2, equal to Tr Q^2 over the W roots; as a complex scalar it counts 2/2 = 1, so
   (2 c(1) + 1 c(0))/(4/3) = -21/4 comes out with the 1 counted on the Goldstone's roots.
4. Each extra charged complex scalar lighter than the reading scale mu = M_Z adds (1/4)/(3 pi) ln(mu^2/m^2) to
   1/alpha(0) (c(0)/c(Dirac) = (1/3)/(4/3) = 1/4); heavier than M_Z it adds nothing (decoupled in the modem's reading).
   Room: 0.03 - 0.022 = 0.008. Then one charged scalar must be heavier than about 0.86 M_Z (78 GeV); five (the
   uneaten charged parts of six Higgs-shaped doublets) at one mass, heavier than about 0.97 M_Z; at m = M_W at most one.
5. A sequential fourth family (charged weight 8/3 in Dirac units: t' 4/3, b' 1/3, tau' 1) at one mass m: allowed by
   alpha(0) only for m above about 0.99 M_Z; at M_W excluded (adds about 0.07). Above M_Z alpha(0) does not see it:
   alpha(0) alone does not exclude a heavy fourth, and H-135 stands on its own data.

## Results (`src/python/physics/particles/goldstones.py`, `tests/particles/test_goldstones.py`, 5 tests, seen red first)
1. HELD. Two W roots, Q = +1 and -1 (Tr_W Q^2 = 2). Each of the 40 doublet roots beta has exactly one W root alpha with
   <alpha, beta> = -1, and alpha + beta is a doublet root on the same ring places: 40 links, each joining a neutral
   root to a charged one. 20 neutral, 10 with Q = -1 (in L), 10 with Q = +1 (in Lbar).
2. HELD. 20 opposite pairs, 10 complex doublets H_{jk}, one per pair {j, k} of the ring's five places. With k0 = 0:
   4 are the families' L ({0, j}, 16 roots), 6 are Higgs-shaped ({j, k} away from 0, 24 roots). This is CRY-156's
   40 = 24 + 16 and CRY-2090's six neutral Higgs-shaped pairs, now on the current labels.
3. HELD. For each of the 20 neutral doublet roots beta0, the W's two roots carry +-beta0 to exactly one pair of
   opposite charged roots (W- beta0 -> beta-, W+ (-beta0) -> -beta-, the other two sums not roots). Tr_G Q^2 = 2 =
   Tr_W Q^2; one complex charged scalar per W pair. Then
       (c(1) Tr_W Q^2 + c(0) n_G Tr_G Q^2 / 2) / (2 c(1/2)) = (2 (-11/3) + 1 (1/3)) / (4/3) = -21/4,
   equal to run 2539's `w_weight()`; the 1 is n_G = 1, counted on roots.
4. HELD. Room left: 0.03 - (137.0578 - 137.0360) = 0.00821. A charged complex scalar has w = c(0)/(2 c(1/2)) = 1/4.
       m >= M_Z exp(-3 pi r / (2 k w)):
   one scalar: m >= 0.857 M_Z = 78.1 GeV; the five uneaten charged parts of the six Higgs-shaped doublets at one mass:
   m >= 0.970 M_Z = 88.4 GeV (all nine uneaten of the ten: 0.983 M_Z = 89.6 GeV). One scalar at M_W adds 0.0067: at
   most one at M_W. At or above M_Z: no bound (the modem's reading at M_Z decouples it).
5. HELD. A family's charged Dirac pairs weigh (1/2) Tr Q^2 over its sixteen roots = (1/2)(16/3) = 8/3. A sequential
   fourth at one mass below M_Z needs m >= 0.986 M_Z = 89.9 GeV; at M_W it adds 0.0715, more than eight times the
   room: excluded there. Above M_Z alpha(0) does not see it. alpha(0) alone excludes a fourth family only below the Z;
   H-135 (a heavy chiral fourth excluded by gg -> h) stands on its own data and is untouched by this run.

What moved: the W's -21/4 was a count on the W roots plus one Goldstone by the textbook; now the Goldstone is a pair of
roots too, the image of the vev under the W's two roots, and its charge trace is counted. New: alpha(0) as a bound on
light charged states, in closed form.

## Slips
- The brief wrote the scalar's term as (1/3)/(3 pi) ln(mu^2/m^2). With the weight 1/4 of a Dirac pair it is
  (1/4)/(3 pi) ln(mu^2/m^2) = (1/(12 pi)) ln(mu^2/m^2): the 1/3 is c(0) per complex scalar, the 1/4 is c(0)/(4/3).
  The code uses c(0)/(2 c(1/2)) from the spin law, so 1/4.
- First version of the module imported modem.screening from particles: `test_sides` caught the wrong-way read. The spin
  law is now passed in as an argument (the test passes `screening.spin_weight`), and Tr_W Q^2 and the family's
  Tr Q^2 are counted on the roots in the module (the test checks they equal screening's counts).

## Limits
- The bracket is used through incidence (alpha + beta a root iff <alpha, beta> = -1); in a simply laced algebra the
  structure constant is then nonzero, which is all the count needs. Signs of the structure constants are not used.
- The vev is taken along neutral doublet roots; for a vev spread over several doublets each W root carries it to one
  vector, so the count stays one complex scalar per W pair (said in the module; the test checks single roots).
- Which doublets are scalars rests on the ring place k0 set aside (the families are the four leaving out k0); the roots
  fix charges, the split 4 + 6 fixes which are matter.
- The budget 0.03 is the tolerance of run 2538's test, typed in the test as BUDGET; it should become a config setting.
- The bound is one loop and in the modem's reading at M_Z (MS-bar-like decoupling): anything heavier than M_Z is
  invisible to alpha(0) here. The spin law c(s) stays borrowed (config "spin_screening_law").
- Neutral uneaten components do not screen the photon and are not bounded here.
