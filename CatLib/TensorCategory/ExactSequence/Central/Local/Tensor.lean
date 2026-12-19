/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:18:20 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Monoidal

/-! # Relative product and braiding of local central modules -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Limits MonoidalEM TensorFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasReflexiveCoequalizers C]
    [Polyad.TensorExact C] {M : C} [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)]
local notation "T" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection left_iso right_iso
set_option maxHeartbeats 500000
variable [Canonical M]
local notation "L" => liftAlgebra M
open CategoryTheory.Monoidal Functor.LaxMonoidal
variable (M)
local notation "E" => equivalenceTransported (equivalence M)
set_option quotPrecheck false
local notation "Z" => RelativeCenter.induced (T).adj
set_option backward.isDefEq.respectTransparency false

attribute [local instance] lax

theorem iso_inv (A : Local M) :
    ((forgetIso M).inv.app A).f = 𝟙 (underlying A).A := by
  change (((E).invFunIdAssoc (forgetLocal M)).hom.app A).f = _
  rw [Equivalence.invFunIdAssoc_hom_app]
  rfl

theorem iso_hom (A : Local M) :
    ((forgetIso M).hom.app A).f = 𝟙 (underlying A).A := by
  have h := congrArg Center.Hom.f ((forgetIso M).hom_inv_id_app A)
  rw [Center.comp_f,iso_inv,Center.id_f] at h
  erw [comp_id] at h
  exact h

omit [CentralMonObj M] [Canonical M] in
theorem induced_tensor (A B : Center (RightModules M)) :
    (μ (Z) A B).f = q A.1 B.1 := by
  rw [RelativeCenter.induced_μ]
  exact (Adjunction.IsMonoidal.leftAdjoint_μ (adj := (T).adj) A.1 B.1).symm

theorem inverse_tensor (A B : Local M) :
    (μ ((E).inverse ⋙ (Z)) A B).f = q (underlying A) (underlying B) := by
  rw [comp_μ,Center.comp_f,induced_tensor,RelativeCenter.induced_map]
  change q (underlying A) (underlying B) ≫
    ((equivalence M).unit.app (upstairs A ⊗ upstairs B)).f.f = _
  rw [unit_carrier]
  erw [comp_id]

theorem forget_tensor (A B : Local M) :
    (μ (forgetLocal M) A B).f = q (underlying A) (underlying B) := by
  have h := congrArg Center.Hom.f ((iso_monoidal M).tensor A B)
  rw [Center.comp_f,Center.comp_f,Center.tensor_f,iso_hom,iso_hom,iso_hom,inverse_tensor] at h
  erw [comp_id,id_tensorHom_id,id_comp] at h
  exact h

theorem relative_braiding (A B : Local M) :
    q (underlying A) (underlying B) ≫ ((forgetLocal M).map (β_ A B).hom).f =
      (((forgetLocal M).obj A).2.β (underlying B).A).hom ≫ q (underlying B) (underlying A) := by
  have h := congrArg Center.Hom.f ((laxBraided M).braided A B)
  rw [Center.comp_f,Center.comp_f,forget_tensor,forget_tensor] at h
  exact h

end CatLib.CentralLocal
