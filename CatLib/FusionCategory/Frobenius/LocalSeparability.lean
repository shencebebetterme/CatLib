/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:01:43 +08:00
-/
module

public import CatLib.FusionCategory.FrobeniusSeparability

/-! # Separability over the base ring from a unit Casimir scalar

Let the unit generate the invariant vectors of an algebra and let a
retraction of the unit induce a perfect multiplication pairing. If closing
the inverse copairing gives a unit scalar, rescaling the Frobenius
coproduct by its inverse splits multiplication as a bimodule map.
This step works over the base ring before passage to a residue field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalSeparability
open CategoryTheory MonoidalCategory MonObj FrobeniusPairing
set_option backward.isDefEq.respectTransparency false

variable (R : Type*) [CommRing R] {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C]
    {A : C} [MonObj A]

/-- Multiplication after a bimodule map acts by the same scalar as on
the unit vector. This only uses linearity for the left regular action. -/
theorem mul_after_bimodule {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s)
    {a : R} (ha : η[A] ≫ s ≫ μ[A] = a • η[A]) : s ≫ μ[A] = a • 𝟙 A := by
  have lin : μ[A] ≫ s ≫ μ[A] = A ◁ (s ≫ μ[A]) ≫ μ[A] := by
    rw [← Category.assoc, hs.1, Category.assoc, Category.assoc, ← MonObj.mul_assoc_flip,
      whiskerLeft_comp, Category.assoc]
  apply (cancel_epi (ρ_ A).hom).mp
  rw [← MonObj.mul_one, Category.assoc, lin, ← whiskerLeft_comp_assoc, ha,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Category.comp_id]

theorem bimodule_smul (a : R) {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s) :
    IsBimoduleComultiplication (a • s) := by
  simp only [IsBimoduleComultiplication, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  exact ⟨congrArg (a • ·) hs.1, congrArg (a • ·) hs.2⟩

/-- A bimodule comultiplication whose product is a unit scalar on
the algebra unit gives a separability section. -/
theorem separable_of_bimodule {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s)
    {a : R} (ha : IsUnit a) (hu : η[A] ≫ s ≫ μ[A] = a • η[A]) :
    IsSeparableAlgebraObject A := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨(↑u⁻¹ : R) • s, bimodule_smul R _ hs, ?_⟩
  rw [Linear.smul_comp, mul_after_bimodule R hs hu, ← mul_smul, Units.inv_mul, one_smul]

variable [RightRigidCategory C] (t : A ⟶ 𝟙_ C) [IsIso (toDual t)]
    (ht : η[A] ≫ t = 𝟙 _) (connected : ∀ x : 𝟙_ C ⟶ A, ∃ a : R, x = a • η[A])
include ht connected

omit [MonoidalLinear R C] [MonoidalPreadditive C] [IsIso (toDual t)] [RightRigidCategory C] in
/-- On the space of invariants, any retraction of the unit recovers
the coefficient of the generator. No choice of scalar coordinates on
endomorphisms of the tensor unit is needed. -/
theorem invariant_retraction (x : 𝟙_ C ⟶ A) : (x ≫ t) ≫ η[A] = x := by
  obtain ⟨a, rfl⟩ := connected x
  rw [Linear.smul_comp, ht, Linear.smul_comp, Category.id_comp]

omit [MonoidalLinear R C] [MonoidalPreadditive C] in
theorem cup_mul {a : R} (h : (exactPairing t).coevaluation' ≫ μ[A] ≫ t = a • 𝟙 (𝟙_ C)) :
    (exactPairing t).coevaluation' ≫ μ[A] = a • η[A] := by
  rw [← invariant_retraction R t ht connected ((exactPairing t).coevaluation' ≫ μ[A]),
    Category.assoc _ μ[A] t, h, Linear.smul_comp, Category.id_comp]

/-- The Casimir scalar being a unit suffices for separability over
an arbitrary commutative base ring. -/
theorem separable (h : ∃ a : R, IsUnit a ∧
    (exactPairing t).coevaluation' ≫ μ[A] ≫ t = a • 𝟙 (𝟙_ C)) :
    IsSeparableAlgebraObject A := by
  obtain ⟨a, ha, eq⟩ := h
  let := exactPairing t
  have cap : ε_ A A = μ[A] ≫ t := toDual_evaluation t
  apply separable_of_bimodule R (comul_bimodule t cap) ha
  rw [← Category.assoc, unit_comul]
  exact cup_mul R t ht connected eq

end CatLib.Frobenius.LocalSeparability
