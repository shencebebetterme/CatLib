/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:58:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.UnitActions
public import CatLib.TensorCategory.Module.MoritaBimodules
public import CatLib.TensorCategory.Condensation.TensorQuotient
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Forgetting bimodule actions of the tensor unit

Both actions are forced by the two unit laws. The balanced quotient
therefore identifies two equal maps, and the forgetful equivalence is
strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C]
local notation "I" => Mon.trivial C
local notation "U" => Bimod.forget (A := I) (B := I)

theorem unitForget_isEquivalence : (U).IsEquivalence := by
  let E := RightModules.unitBimodEquivalence (I)
  let H := ModuleInternalHom.unitModuleEquivalence C
  exact inferInstanceAs (E.inverse ⋙ H.toFunctor).IsEquivalence

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

theorem unitTensorQuotient_isIso (P Q : Bimod (I) (I)) :
    IsIso (bimoduleTensorQuotient (I) P Q) := by
  apply coequalizer.π_of_eq
  have pr : P.actRight = (ρ_ P.X).hom :=
    ModuleInternalHom.unitAction C ((RightModules.ofUnitBimod (I)).obj P)
  rw [pr, RightModules.unitBimod_actLeft]
  monoidal

/-- Forgetting the two unit actions exhibits the unit endobimodule
category as the original tensor category. -/
@[instance_reducible] def unitForgetMonoidal : (U).Monoidal := by
  let : IsIso (Functor.LaxMonoidal.ε (U)) := inferInstanceAs (IsIso (𝟙 (𝟙_ C)))
  let (P Q : Bimod (I) (I)) : IsIso (Functor.LaxMonoidal.μ (U) P Q) :=
    unitTensorQuotient_isIso C P Q
  exact Functor.Monoidal.ofLaxMonoidal _

theorem exists_unitAlgebra (B : Mon C) :
    ∃ M : Mon (Bimod (I) (I)), Nonempty ((U).mapMon.obj M ≅ B) := by
  let := unitForgetMonoidal C
  let := unitForget_isEquivalence C
  exact (Functor.essImage_mapMon (F := U) (M := B)).mpr
    ⟨(U).objPreimage B.X, ⟨(U).objObjPreimageIso B.X⟩⟩

end CatLib.Bimodule
