import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134304_aux

theorem PEqualNP.Outside.L_meta_134304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873439598249994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134304_aux.witness (by decide +kernel)
