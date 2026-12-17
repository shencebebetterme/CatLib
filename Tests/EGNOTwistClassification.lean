/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:59:00 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.TwistClassification

/-! The classifying map keeps Rep(H) fixed and sends J to (Forget, J). -/

open CatLib
open scoped TensorProduct

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example (J K : BialgebraTwist k H) : J.fiber ≈ K.fiber ↔
    ∃ v : Hˣ, K.val.val = Coalgebra.comul (R := k) v.val * J.val.val *
      ((v⁻¹).val ⊗ₜ[k] (v⁻¹).val) :=
  (J.fiber_iso_iff K).trans (exists_congr fun v => J.gaugeBy_iff K v)

example (J : BialgebraTwist k H) :
    (BialgebraTwist.classification k H).symm ⟦J.fiber⟧ = ⟦J⟧ :=
  (BialgebraTwist.classification k H).symm_apply_apply ⟦J⟧

#print axioms BialgebraTwist.gaugeBy_iff
#print axioms BialgebraTwist.GaugeBy.counit_eq_one
#print axioms BialgebraTwist.actionAut
#print axioms BialgebraTwist.tensor_iff
#print axioms BialgebraTwist.isMonoidal_iff
#print axioms BialgebraTwist.fiber_iso_iff
#print axioms BialgebraTwist.exists_fiber
#print axioms BialgebraTwist.classification
