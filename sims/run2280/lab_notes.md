# Run 2280: the table of meetings of three (the corners of Feynman diagrams), against the Standard Model

## Searched first
`registry.py find vertex / feynman / "W turns" / leptoquark / "vertex census"`, `seen.py vertex`.
- CRY-460: a (B, L) census of vertices in the old labels, Lean on the old crystal (96 gauge, 192 Higgs Yukawas conserve
  B and L; 144 leptoquark and 288 triplet ones violate B). Not in the package, not in the tick's frame, no table.
- CRY-945 (run 1802): E8's bracket on labelled roots (old labels): the W turns e_L into nu_L and leaves e^c alone;
  e + e^+ make a wire of 3/8 photon. Single sentences, not a table.
- CRY-213, CRY-229: what E8 holds beyond the standard model must be hidden.
- Run 2275 / physics.light: the diagonal meetings (photon = five chronon pairs + the W pair).
New here: every meeting of three roots, a + b + c = 0, in code (physics.vertices), grouped into rows, each row given its
Standard-Model counterpart or marked beyond it, in both readings; the diagonal rows (photon, Z) from physics.light.

## What is tested
In E8's algebra [E_a, E_b] = N E_(a+b) when a + b is a root: three roots with a + b + c = 0 meet. That is a corner of a
Feynman diagram: two lines in, one out. Plus the diagonal corners (a root with its opposite and a Cartan element:
photon, Z). 240 roots: 240 x 56 / 6 = 2240 triples, 1120 up to taking every root's opposite (the conjugate corner).

## Predictions (before running)
1. Charge and colour are kept at every corner (linear: a check, not news).
2. The W meets only left-handed things (Q, L) and the X; never u^c, d^c, e^c. Gluons never meet L or e^c.
3. The rows split into: the Standard Model's gauge corners (gluon-quark-quark, W-Q-Q, W-L-L, three gluons); its mass
   corners (Q u^c H, Q d^c H, L e^c H) with one matter root standing for the Higgs; and corners beyond it: the X
   (leptoquark / diquark, would let the proton decay), the 20 neutral singlets (family changers), and three matter roots
   that break baryon number.
4. The family structure (tick's frame: the ten Q u^c e^c come in five families, the five-bar d^c L in ten pairs of
   families): gauge corners keep the family; the up-type mass corner Q u^c (Lbar) joins two DIFFERENT families only
   (10 x 10 x 5 is antisymmetric in the family five), so one E8 has no diagonal up-type mass corner; the down-type and
   lepton corners join three different families.
5. Old labels: same split with different family counts (four copies); the W and gluon rows agree.

## Results (exact; `out.txt`; physics.vertices, tests/test_vertices.py)
2240 corners of three (1120 up to the conjugate corner).
Tick's frame: 23 rows, every one on the Standard Model's list or marked beyond it (none unmapped):
- Standard Model gauge corners, 202: gluon with Q, u^c, d^c (60 + 30 + 60); the W with Q (30) and with L (20); three
  gluons (2). Each keeps the family.
- Standard Model mass corners with one matter root read as the Higgs, 660: Q d^c (L as H_d) 360, Q u^c (Lbar as H_u)
  240, L e^c (L as H_d) 60. The W L Lbar row read with L as the Higgs is the W-Higgs-Higgs corner.
- Beyond, 1378: the X (leptoquark and diquark, would decay the proton) 120 + 120 + 60 and its gauge corners 18;
  the 20 neutral family bosons with matter 500 and among themselves 20; three matter roots that change baryon number
  (Q Q dbar 240, u^c d^c d^c 180, u^c e^c dbar 120).
- The W meets only Q, L and the X; never u^c, d^c, e^c. Gluons meet only quarks and the X. (Prediction 2 held.)
- Mass corners never join two fermions of one family: up 240/240 different families, down 360/360 and lepton 120/120
  with the ten's family outside the five-bar's pair. (Prediction 4 held: the family five's antisymmetry.)
- Diagonal corners (photon, Z at sin^2 = 3/8): the textbook's charges, e_L (-1, -1/8), nu (0, 1/2), e^c (1, -3/8),
  u^c (-2/3, 1/4), d^c (1/3, -1/8); gluons and family bosons dark.
Old labels: 94 rows; the W meets only left fermions (d, u, e, nu), Higgs roots (the W-Higgs-Higgs corner) and roots
beyond; gluons only quarks; mass corners through the Higgs-shaped roots join different copies only (as run 2271).
Status totals: SM 130, SM with Higgs 396, beyond 1714.

## Verdicts
1-3 held. 4 held. 5 held (W and gluon rows agree; mass corners cross copies in both readings).
Every corner of the Standard Model that is a meeting of three is in E8: gauge (gluon, W), mass (with a root as the
Higgs), the diagonal ones (photon, Z, W+W- with a Cartan element). Not here: the Higgs's own corners (H^3 arises from
the quartic after breaking; no three Higgs roots sum to zero) and every corner of four.
Beyond: X bosons, family bosons, baryon-changing triples; nature hides them (no proton decay, no flavour-changing
neutral currents seen): they must be heavy or hidden (CRY-229, CRY-460).
The mass corners crossing families inside one E8 is the sharpest finding: either the families of this label are not
the generations, or a mass needs more than one E8 (run 2271: inside one copy the shortest chain is two corners).

## Standing
The roots, their sums and the labels are exact; that the meetings are the corners of diagrams is E8's bracket (standard);
the names attached to rows are the tick's-frame labels (reading A) and the old labels (reading B); reading a matter root
as the Higgs is a reading.

- Driver removed from the package on 15 Dec, last in commit 1facc051: particles.vertices.diagonal_rows.
