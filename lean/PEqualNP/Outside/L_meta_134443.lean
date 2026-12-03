import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134443_aux

theorem PEqualNP.Outside.L_meta_134443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18316419995543796464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134443_aux.witness (by decide +kernel)
