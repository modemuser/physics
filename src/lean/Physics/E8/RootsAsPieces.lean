import Physics.E8.Storeys

/-!
# The 240 roots of E8 as patterns of ones and noughts (the second read's Lean targets)

**Records:** MAT-130
**Shows:**
- Provides declarations for the 240 roots of e8 as patterns of ones and noughts (the second read's lean targets).
**Does not show:**
- Root-system and diagram statements only; does not identify roots with physical particles or introduce spacetime coordinates.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.RootsAsPieces

/-- Ensures `Physics.E8.RootsAsPieces` is registered as an openable namespace alongside `export` aliases. -/
protected def _p2TrunkShim : Unit := ()

export Physics.E8.Basic (
  adjB nodesOn linksOn xz qForm stepL compL pieces
  oddPieces qForm_E8 parity_E8 pieces_E8 oddPieces_iff_E8 oddPieces_E8_card pat pat_neg
  roots_mod2_count roots_mod2_image roots_mod2_card A8 pieces_A8 oddPieces_iff_A8 oddPieces_A8_card certA8
  A8_posRoots_card E7 Cmod spare spareB spare_eq spare_killed spare_unique
  spare_pieces spare_odd cert7 E7_roots_card spare_not_root top_root_spare reflMat coxeter
  coxeter2 colA8 colB8 colA7 colB7 indepB coverB colours_E8
  colours_E7 cox8_pow15 cox8_no_fixed cox8_period cox7_pow9 cox7_fixed3 cox7_spare cox8_int
  cox7_int par tree_links tops tops_eq tops_eq_pieces grade_E8 grade_one_chain
  grade_two_chain
)

end Physics.E8.RootsAsPieces
