# Run 2320: asserts at every corner, B - L, the photon and gluons, and the registry pass
Tom (12 Dec): "add all easy tests, and keep the registry updated, obviously, always ... Ideally, at some point, CI
should check your claim, check your proof, and tick box."
## Searched
registry: "proton decay" (CRY-467, CRY-997: old crystal), "baryon number" (CRY-269, CRY-1885), "B-L" (MAT-098, MAT-099,
old map). Established: H-140 (proton lifetime against the X roots, undecided), H-020 (sin^2 theta_W = 3/8 and proton
decay, part), H-137 (photon mass bound, undecided).
## Predicted
C1. Every corner of E8 keeps charge and colour (both are linear in the root): the asserts never fire with all 240
    standing.
C2. B - L is a Cartan charge on families; B and L are not (X changes B).
C3. The standing doublet leaves the photon and all gluons untouched and moves the W.
C4 (proton): not predicted; to be computed if C2 shows the standing roots carry B - L.
## Results (`run.py`, `out.txt`; tests in test_particles and test_masses)
- C1 HELD: corner_matrix now checks every corner (invariants.check_charge_kept, check_colour_kept); with all 240
  standing none fires (0.5 s); forged corners trip them.
- C2 HELD only with a place set aside: on all 200 roots with a hand B - L is not linear; with ring place k0 set aside
  (run 2180's convention C1: the four families leaving out k0, 120 roots) it is exactly linear; B and L alone are not.
  Values off the families: X +-2/3; gluon, W, ring away from k0: 0; ring touching k0: +-1; L on pairs with k0: -1,
  without k0: 0 (Higgs-like). Package: particles.b_minus_l, in_family.
- C3 HELD.
- C4: every standing set the tick keeps (unions of S^6 orbits, which run round all five places) holds L roots of both
  kinds, so the standing roots break B - L by one unit per corner, and the X roots change B. Proton stability is a
  real calculation (H-140), not an easy test: recorded as the open question CRY-NEW-51.
## The registry pass (runs 2310 to 2320)
Records CRY-NEW-38 to CRY-NEW-52 (provisional ids of this branch; real ids on the merge). H-112, H-115, H-116 set to
'part' with record CRY-NEW-49.
