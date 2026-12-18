/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:08:47 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentSubcategory
public import CatLib.FusionCategory.Grading.ImageConstituents

/-! # Fixed-stage bounds for adjoint series under tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] {n : ℕ}

/-- A fixed bound on the nilpotency class passes to the tensor image. -/
theorem TensorConstituents.adjoint_bound (R : TensorConstituents k C D)
    (h : ∀ X : C, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) :
    adjointSubcategory^[n] (R.image ⊤) ≤ IsSumOfTensorUnits := by
  have le (m : ℕ) : adjointSubcategory^[m] (R.image ⊤) ≤ R.image (tensorUpperCentral m) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',tensorUpperCentral]
      exact (adjointSubcategory_mono ih).trans (R.adjoint_image_le _)
  exact (le n).trans ((R.image_mono (fun X => (h X).mp)).trans R.image_unit.le)

variable (k) in
theorem upperCentral_of_equivalence (e : C ≌ D) [e.functor.Linear k] [e.functor.Monoidal]
    (h : ∀ X : C, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) :
    ∀ X : D, tensorUpperCentral n X ↔ IsSumOfTensorUnits X := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have t := (TensorConstituents.ofFunctor k e.functor).adjoint_bound h
  rw [TensorConstituents.image_top_equivalence] at t
  have eq (m : ℕ) : adjointSubcategory^[m] (⊤ : ObjectProperty D) = tensorUpperCentral m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,tensorUpperCentral]
  rw [eq] at t
  exact fun X => ⟨t X,units_le_upperCentral n X⟩

variable [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
attribute [local instance] ClosedSimpleClasses.fusionCategory

theorem ClosedSimpleClasses.upperCentral_bound
    (h : ∀ X : C, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) :
    ∀ X : S.Category, tensorUpperCentral n X ↔ IsSumOfTensorUnits X := by
  intro X
  refine ⟨fun hx => ?_,units_le_upperCentral n X⟩
  exact (isSumOfTensorUnits_map_iff S.property.ι (.ofFullyFaithful _) X).mp
    ((h _).mp (S.upperCentral_obj n X hx))

theorem ClosedSimpleClasses.adjoint_bound
    (h : ∀ X : S.Category, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) :
    adjointSubcategory^[n] S.property ≤ IsSumOfTensorUnits := by
  have t := (TensorConstituents.ofFunctor k S.property.ι).adjoint_bound h
  rw [TensorConstituents.image_top_eq] at t
  exact ((adjointSubcategory_mono.iterate n) (show S.property ≤ S.property.ι.essImage from
    fun X hx => ⟨⟨X,hx⟩,⟨Iso.refl _⟩⟩)).trans t

end CatLib
