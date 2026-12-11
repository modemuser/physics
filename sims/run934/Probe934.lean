import Physics.Statics.Bodies.NewtonPotential
open Physics.GreenFunction Finset Filter Topology
#check @LinearMap.injective_iff_surjective
#check @EuclideanSpace.norm_eq
#check @WithLp.toLp
#check @abs_norm_sub_norm_le
#check @Finset.sum_coe_sort
#check @Function.Injective.tendsto_cofinite
#check @tendsto_finset_sum
#check @Filter.mem_inf_principal
example (x s : Z3) : True := by
  let v : Z3 → EuclideanSpace ℝ (Fin 3) := fun y => WithLp.toLp 2 (fun i => (y i : ℝ))
  have : eucl x = ‖v x‖ := by
    simp [eucl, v, EuclideanSpace.norm_eq]
  trivial
