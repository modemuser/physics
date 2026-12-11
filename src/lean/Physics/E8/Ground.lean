import Physics.E8.Storeys

/-!
# Ground file: the chain of storeys and the ceiling of each step

**Records:** CRY-003
**Shows:**
- Here a storey `E_n` is the root subsystem spanned by the first `n` nodes of the `E8` Dynkin diagram in Bourbaki order.
- `chain`: one statement of the chain. Storey 0 is empty, storey 8 is all of E8's roots, each storey lies in the next, the storeys hold 0, 2, 4, 8, 20, 40, 72, 126, 240 roots and the slabs 2, 2, 4, 12, 20, 32, 54, 114, which add to 240, and 240 + 8 = 248.
- `ceiling n`: the coefficient on the node that step `n` adds (node `n + 1`). As a reading of the roots of storey `n + 1` it is the pairing with that storey's one direction that the storey below does not see (textbook: the fundamental coweight of the new node).
- `ceiling_below`: a root of storey `n` has ceiling `n` nought.
- `mem_slab_iff`: slab `n + 1` is exactly the roots of storey `n + 1` with ceiling `n` not nought.
- `ceiling_range`: for the seven steps below the roof, every root of storey `n + 1` has ceiling `n` equal to -1, 0 or 1. `ceiling_roof`: at the last step it lies between -2 and 2, and it is 2 only for the top root `θ` and -2 only for `-θ`.
**Does not show:**
- E8 itself (Mathlib's Cartan matrix `CartanMatrix.E 8`) and the order of its eight nodes: Bourbaki's order, which is the order `Physics.E8.Storeys` already uses and the model's own (node 3 hangs on node 1, node 4 on node 3, node 2 on node 4, then 5, 6, 7, 8 in a row). Storey `n` is the first `n` nodes.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.Ground

/-- Ensures `Physics.E8.Ground` is registered as an openable namespace alongside `export` aliases. -/
protected def _p2TrunkShim : Unit := ()

export Physics.E8.Basic (
  Storey Slab ceiling chain ceiling_below mem_slab_iff ceiling_range ceiling_roof
  ceiling_mirror ceiling_neg SlabAt mem_slabAt slab_up_card ceilings_fix_root
)

end Physics.E8.Ground
