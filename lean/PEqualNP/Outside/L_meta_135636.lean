import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135636_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135636_aux

theorem PEqualNP.Outside.L_meta_135636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217241644342050577 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135636_aux.witness (by decide +kernel)
