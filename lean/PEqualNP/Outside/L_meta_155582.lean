import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155582_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_155582_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155582 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072301761572438015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155582_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155582_aux.witness], by decide, ?_⟩
  decide +kernel
