/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:20:03 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.BraidedFormula

/-! # Unimodularity of internal module categories -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

open Augmented RightModules Radford Bimonad
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

theorem character_iso_iff {A : Mon C} (a b : A ⟶ Mon.trivial C)
    {X Y : C} (h : IsTensorInvertible Y) :
    Nonempty ((restrictCharacter A a).obj X ≅ (restrictCharacter A b).obj Y) ↔
      Nonempty (X ≅ Y) ∧ a = b := by
  constructor
  · rintro ⟨i⟩
    let j : X ≅ Y := (rightModuleMonad A.X).forget.mapIso i
    refine ⟨⟨j⟩,?_⟩
    let := h.isEquivalence_tensorLeft
    apply Mon.Hom.ext
    apply (tensorLeft Y).map_injective
    apply (cancel_mono (ρ_ Y).hom).mp
    apply (cancel_epi (j.hom ▷ A.X)).mp
    change j.hom ▷ A.X ≫ Y ◁ a.hom ≫ (ρ_ Y).hom = j.hom ▷ A.X ≫ Y ◁ b.hom ≫ (ρ_ Y).hom
    have t := hom_comm _ i.hom
    rw [restrictCharacter_action,restrictCharacter_action] at t
    change j.hom ▷ A.X ≫ Y ◁ b.hom ≫ (ρ_ Y).hom = (X ◁ a.hom ≫ (ρ_ X).hom) ≫ j.hom at t
    rw [t,← whisker_exchange_assoc,assoc]
    erw [rightUnitor_naturality]
  · rintro ⟨⟨i⟩,rfl⟩
    exact ⟨(restrictCharacter _ a).mapIso i⟩

theorem unit_iff [RightRigidCategory C] {I D : C} (h : IsTensorInvertible I) :
    Nonempty (D ⊗ (Iᘁ : C) ≅ 𝟙_ C) ↔ Nonempty (I ≅ D) := by
  obtain ⟨_,_⟩ := h.pairing_isIso (Iᘁ)
  constructor
  · rintro ⟨i⟩
    exact ⟨(λ_ I).symm ≪≫ whiskerRightIso i.symm I ≪≫ (α_ _ _ _) ≪≫
      whiskerLeftIso D (asIso (ε_ I (Iᘁ))) ≪≫ ρ_ D⟩
  · rintro ⟨i⟩
    exact ⟨whiskerRightIso i.symm _ ≪≫ (asIso (η_ I (Iᘁ))).symm⟩

variable (k : Type*) [Field k] {V : Type*} [Category* V] [FiniteMultitensorCategory k V]
    {H : V} [MonObj H] [ComonObj H] (r : Data H)
    {I : V} (d : Integral r.augmentation I)

include d in
theorem Data.integral_invertible : IsTensorInvertible I := by
  let := r.bimonad
  exact d.invertible_of_fusion k (r.fusion r.S r.left r.right) rfl

theorem Data.unitIso :
    letI := r.modules k
    Nonempty (trivial r.augmentation ≅ 𝟙_ (RightModules H)) := by
  let := r.bimonad
  exact ⟨trivialIso k (e := r.augmentation) rfl⟩

/-- Corollary 5.4, in the central right-module setting. -/
theorem Data.unimodular {χ : Mon.mk H ⟶ Mon.trivial V} (h : d.Character χ) :
    letI := r.modules k
    Nonempty (modular k (RightModules H) ≅ 𝟙_ (RightModules H)) ↔
      Nonempty (I ≅ modular k V) ∧ χ = r.augmentation := by
  obtain ⟨i⟩ := r.formula_of_character k d h
  obtain ⟨j⟩ := r.unitIso k
  rw [← unit_iff (r.integral_invertible k d),
    ← character_iso_iff χ r.augmentation (isTensorInvertible_unit (C := V))]
  exact ⟨fun ⟨w⟩ => ⟨i.symm ≪≫ w ≪≫ j.symm⟩,fun ⟨w⟩ => ⟨i ≪≫ w ≪≫ j⟩⟩

end CatLib.CentralHopf
