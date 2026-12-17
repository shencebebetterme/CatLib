/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ActionAlgebra

/-! # Specialization of the internal-end comparison to complex fusion categories -/

@[expose] public section
noncomputable section

namespace CatLib.MoritaClassification.Actions
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj ModuleInternalHom Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

export CatLib.MixedGram (action_isMonHom)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Equal carriers suffice for invertibility of an algebra map from a
connected separable algebra. No braiding or commutativity is required. -/
theorem algebra_iso_of_same_carrier (A B : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1)
    (e : A.X ≅ B.X) (f : A.X ⟶ B.X) [IsMonHom f] : Nonempty (A ≅ B) :=
  MixedGram.algebra_iso_of_same_carrier ℂ A B sep conn e f

variable {N : Type*} [Category* N] [MonoidalLeftAction C N]

/-- A left A-action on n identifies A with the end algebra whenever
their underlying objects are isomorphic. -/
theorem internal_end_iso_of_action (A : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1)
    {n : N} [ModObj A.X n] {H : C} (h : ModuleInternalHom C n n H)
    (e : A.X ≅ H) : Nonempty (A ≅ endAlgebra h) :=
  MixedGram.internal_end_iso_of_action ℂ A sep conn h e

end CatLib.MoritaClassification.Actions
