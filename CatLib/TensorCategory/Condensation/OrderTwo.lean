/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:34:00 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.UnitaryMultiplication

/-! # The normalized regular algebra of an order-two object -/
@[expose] public section
noncomputable section
namespace CatLib.UnitaryMultiplication
open CategoryTheory MonoidalCategory MonObj UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [UnitaryMonoidalCategory C] {A : C} [MonObj A] {X : C}

variable {J : C} (v : J ⟶ A) (e : J ⊗ J ≅ 𝟙_ C)

omit [DaggerCategory C] [UnitaryMonoidalCategory C] in
theorem left_square (sq : (v ⊗ₘ v) ≫ μ[A] = e.hom ≫ η[A]) :
    (α_ J J A).hom ≫ J ◁ left v ≫ left v = e.hom ▷ A ≫ (λ_ A).hom := by
  calc
    _ = (J ◁ v) ▷ A ≫ (α_ J A A).hom ≫ J ◁ μ[A] ≫ left v := by
      rw [associator_naturality_middle_assoc,← whiskerLeft_comp_assoc]
      rfl
    _ = _ := by
      rw [← intertwine,left,← comp_whiskerRight_assoc,← Category.assoc (J ◁ v),
        ← tensorHom_def',sq,comp_whiskerRight,Category.assoc,one_mul]

omit [DaggerCategory C] [UnitaryMonoidalCategory C] in
theorem left_mono (sq : (v ⊗ₘ v) ≫ μ[A] = e.hom ≫ η[A]) : Mono (left v) := by
  have t : IsIso (J ◁ left v ≫ left v) := by
    have h := left_square v e sq
    rw [← Iso.eq_inv_comp] at h
    rw [h]
    infer_instance
  let : Mono (J ◁ left v) := mono_of_mono (J ◁ left v) (left v)
  constructor
  intro Z f g eq
  have a : J ◁ f = J ◁ g := (cancel_mono (J ◁ left v)).mp (by
    rw [← whiskerLeft_comp,← whiskerLeft_comp,eq])
  apply (cancel_epi (λ_ Z).hom).mp
  rw [← leftUnitor_naturality,← leftUnitor_naturality]
  apply (cancel_epi (e.hom ▷ Z)).mp
  rw [← whisker_exchange_assoc,← whisker_exchange_assoc]
  apply (cancel_epi (α_ J J Z).inv).mp
  rw [← associator_inv_naturality_right_assoc,← associator_inv_naturality_right_assoc,a]

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem swap (ue : IsUnitaryIso e)
    (sq : (v ⊗ₘ v) ≫ μ[A] = e.hom ≫ η[A])
    (total : dagger η[A] ≫ η[A] + dagger v ≫ v = (2 : ℂ) • 𝟙 A) :
    IsCoisometry (left v) := by
  have a : J ◁ η[A] ≫ left v = (ρ_ J).hom ≫ v := by
    rw [left,whisker_exchange_assoc,mul_one,rightUnitor_naturality]
  have b : J ◁ v ≫ left v = e.hom ≫ η[A] := by
    rw [left,← Category.assoc,← tensorHom_def',sq]
  have l := congrArg (fun z => dagger (left v) ≫ J ◁ z ≫ left v) total
  simp only [MonoidalPreadditive.whiskerLeft_add,whiskerLeft_comp,MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Preadditive.add_comp,
    Preadditive.comp_add,Category.assoc] at l
  rw [← Category.assoc,← dagger_whiskerLeft,← DaggerCategory.dagger_comp,a,
    ← Category.assoc (dagger (left v)),← dagger_whiskerLeft,← DaggerCategory.dagger_comp,b,
    DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,ue,
    show dagger (ρ_ J).hom = _ from rightUnitor_unitary J,Category.assoc,
    Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id_assoc,add_comm,total] at l
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) l.symm

theorem order_two (ue : IsUnitaryIso e)
    (sq : (v ⊗ₘ v) ≫ μ[A] = e.hom ≫ η[A])
    (total : dagger η[A] ≫ η[A] + dagger v ≫ v = (2 : ℂ) • 𝟙 A) :
    IsNormalizedQSystem A := by
  have r := swap v e ue sq total
  refine normalized _ _ total ?_ r ?_ ?_
  · rw [left,one_mul]
    exact (leftUnitor_unitary A).coisometry
  · rw [left,one_mul,show dagger (λ_ A).hom = _ from leftUnitor_unitary A,Iso.hom_inv_id]
  · let := left_mono v e sq
    apply (cancel_mono (left v)).mp
    rw [Category.assoc,r,Category.comp_id,Category.id_comp]

end CatLib.UnitaryMultiplication
