import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134477_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134477_aux

theorem PEqualNP.Outside.L_meta_134477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084831028555235157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134477_aux.witness (by decide +kernel)
