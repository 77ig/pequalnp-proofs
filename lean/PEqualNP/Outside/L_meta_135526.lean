import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135526_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135526_aux

theorem PEqualNP.Outside.L_meta_135526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299330576050019807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135526_aux.witness (by decide +kernel)
