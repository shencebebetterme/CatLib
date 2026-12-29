/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:46:31 +08:00
-/
module

import CatLib.Models.SlTwo.QuantumMonoidal

/-! # The standard parameter and coherent tilting comparison at every positive level -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory CatLib.SlTwo CatLib.QuantumSL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (ℓ : ℕ) (pos : 0 < ℓ)
local notation "q" => Weyl.principal ℓ

include pos in
example :
    letI := Weyl.tensorStable (Weyl.principal_primitive ℓ)
    TensorCategory.IsTensorEquivalent ℂ (Tilting.Quotient (q)) (SU2 ℓ) :=
  Weyl.principal_tensor_equivalent ℓ pos

include pos in
example :
    let h := Weyl.principal_primitive ℓ
    letI := Weyl.tensorStable h
    let E := Weyl.su2 h
    ∃ _ : E.functor.Monoidal, ∃ _ : E.inverse.Monoidal,
      E.IsMonoidal ∧ E.functor.Linear ℂ ∧ E.inverse.Linear ℂ ∧
        Nonempty (E.functor.obj ((Tilting.project (q)).obj (Tilting.standard (q))) ≅
          (SU2.data ℓ).spinHalf pos) := by
  let h := Weyl.principal_primitive ℓ
  let := Weyl.tensorStable h
  let E := Weyl.su2 h
  let : E.functor.Linear ℂ := inferInstanceAs ((Weyl.generators h).comparison.functor.Linear ℂ)
  let : E.functor.Monoidal := (Weyl.su2_monoidal h pos (Weyl.principal_val ℓ)).some
  let := E.inverseMonoidal
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨Weyl.spinHalfIso h pos⟩⟩

include pos in
example :
    letI := Weyl.tensorStable (Weyl.inv_primitive (Weyl.principal_primitive ℓ))
    TensorCategory.IsTensorEquivalent ℂ (Tilting.Quotient (q)⁻¹) (SU2 ℓ) :=
  Weyl.principal_inv_tensor_equivalent ℓ pos

include pos in
example {r : ℂˣ} (h : IsPrimitiveRoot ((r : ℂ)^2) (ℓ+2))
    (hne : r ≠ q) (hinv : r ≠ (q)⁻¹) :
    letI := Weyl.tensorStable h
    ¬ Nonempty (Weyl.su2 h).functor.Monoidal := by
  let := Weyl.tensorStable h
  exact fun m => ((Weyl.su2_monoidal_iff_parameter h pos).mp m).elim hne hinv

#print axioms Weyl.principal_tensor_equivalent
#print axioms Weyl.principal_inv_tensor_equivalent
#print axioms Weyl.su2_monoidal_iff_parameter
#print axioms Pieri.monoidal_iff_loop
#print axioms TensorLink.Dual.monoidal_of_levels
