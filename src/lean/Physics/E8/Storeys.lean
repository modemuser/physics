import Physics.E8.Basic

/-!
# The E8 storeys

**Records:** MAT-045, MAT-046
**Shows:**
- Here a storey `E_n` is the root subsystem spanned by the first `n` nodes of the `E8` Dynkin diagram in Bourbaki order.
- Provides declarations for the e8 storeys.
**Does not show:**
- Root-system and diagram statements only; does not identify roots with physical particles or introduce spacetime coordinates.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.Storeys

/-- Ensures `Physics.E8.Storeys` is registered as an openable namespace alongside `export` aliases. -/
protected def _p2TrunkShim : Unit := ()

export Physics.E8.Basic (
  Cm refl IsRoot IsRoot.simple IsRoot.refl roots posRoots refl_neg refl_single IsRoot.neg
  toFun toFun_ofFn toFun_map_neg toFun_eq_of_length toFun_inj dotL dotL_eq reflL
  toFun_reflL unitL toFun_unitL closedB posB nodupB certB Cert Cert.mk Cert.check Cert.sound Cert.diag
  nodupB_nodup posB_nonneg posB_pos Cert.simple' Cert.closed' Cert.pos' Cert.nodup' Cert.isRoot_iff
  Cert.mem_posRoots rootList Cert.mem_rootList Cert.nodup_rootList Cert.finite Cert.ncard_filter Cert.ncard_roots Cert.ncard_posRoots
  upL dedupL mem_of_mem_dedupL level posL level_sound posL_sound storey
  storey_eq_E cert_storey posRoots_storey_card roots_storey_card E8 P8 P8_sub cert8
  E8_roots_card E8_posRoots_card emb emb_toFun emb_neg emb_injective supp towerSet
  TowerCheck towerCheck tower_eq towerSet_mono towerSet_card towerSet_eight towerSet_finite slab
  mem_slab slab_card slabs_disjoint slabs_cover slab_sum roots_plus_rank Iso type_E1
  type_E2 type_E3 type_E4 type_E5 type_E6 type_E7 type_E8 θ
  E8_mulVec_θ θ_isRoot θ_highest grade_eq_pairing grade grade_range grade_card grade_two
  grade_neg_two grade_zero slab_eight refl_grade doublets e7_su2_dims cls cls_neg
  cls_add cls_ne_zero cls_injOn cls_image_card flips_card bit_cap simple_scramble toFun_zipWith
  key key_zipWith key_inj zipWith_bound smallB P8_small P8_len triL
  triK triK_length triL_eq_triK mem_triL triangles_card triangle_invariant not_two_root
)

end Physics.E8.Storeys
