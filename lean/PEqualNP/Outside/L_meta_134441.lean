import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134441_aux

theorem PEqualNP.Outside.L_meta_134441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5003515886267596544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134441_aux.witness (by decide +kernel)
