import Mathlib
import Physics.Stack.ProductsAndRemainder

/-!
# Four to Eight (`FourToEight`)

**Records:** CRY-1539
**Shows:**
- §1 `all240_storey_counts`: cumulative distinct counts of `(p_1..p_n)` across all `240` roots are `5, 13, 29, 51, 83, 127, 183, 240` (`n = 1..8`).
- §2 `matter64_storey_counts`: across the `64` positive Reading B matter roots (`cp (lab 0)..cp (lab 3)`), `(p_1..p_n)` takes `3, 9, 12, 16, 16, 32, 48, 64` distinct values: `p_4` (the hub) resolves all `16` species (`u^c/d^c` and `e^c/nu^c`), `p_5` leaves `16` invariant (`83` orbits on `rl`), and `(p_7, p_8)`.
**Does not show:**
- Bourbaki `E8` simple products `p_1..p_8` (`pAt`) and `rl`, plus `Families.lab` (`cp (lab i)`).
- Explicit Reading A `Y', T3'` label collisions across `p_1..p_5` (`43 / 83` classes mixed, recorded in `sims/earlier stage/T4_FourToEight/results.json`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.FourToEight

open Matrix Physics.E8.Storeys
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Stack.ProductsAndRemainder (pAt)

set_option maxHeartbeats 4000000

private def pPrefixKey (n : ℕ) (v : Vec8) : ℤ :=
  (List.range n).foldl (fun acc k =>
    if h : k < 8 then acc * 10 + (pAt v ⟨k, h⟩ + 4) else acc) 0

private def matter64 : List Vec8 :=
  cp (lab 0) ++ cp (lab 1) ++ cp (lab 2) ++ cp (lab 3)

theorem all240_storey_counts :
    [1, 2, 3, 4, 5, 6, 7, 8].map (fun n => (rl.map (pPrefixKey n)).dedup.length) =
      [5, 13, 29, 51, 83, 127, 183, 240] := by
  decide +kernel

theorem matter64_storey_counts :
    [1, 2, 3, 4, 5, 6, 7, 8].map (fun n => (matter64.map (pPrefixKey n)).dedup.length) =
      [3, 9, 12, 16, 16, 32, 48, 64] := by
  decide +kernel

theorem matter_copy_p78 :
    ((cp (lab 0)).all fun v => decide ((pAt v 6, pAt v 7) = (-1, 0))) = true ∧
    ((cp (lab 1)).all fun v => decide ((pAt v 6, pAt v 7) = (1, -1))) = true ∧
    ((cp (lab 2)).all fun v => decide ((pAt v 6, pAt v 7) = (0, 1))) = true ∧
    ((cp (lab 3)).all fun v => decide ((pAt v 6, pAt v 7) = (0, 0))) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Physics.Tick.FourToEight
