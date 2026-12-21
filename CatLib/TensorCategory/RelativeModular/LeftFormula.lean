/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:26:30 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.LeftIntegral
public import CatLib.TensorCategory.RelativeModular.UnimodularModules
public import CatLib.TensorCategory.Distinguished.ModularOpposite

/-! # Left modules and the two unimodularity criteria

Right modules in the reverse tensor category are left modules. We retain
this reversed tensor order on the module category, which does not change
the modular object by Corollary 3.15.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category MonoidalOpposite
open Augmented RightModules Radford
open scoped MonObj ComonObj HopfObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
theorem reversed_object {I : C} (h : IsTensorInvertible I) :
    letI := FiniteMultitensorCategory.reverseTensor k C
    Nonempty (modular k Cᴹᵒᵖ ⊗ ((mop I)ᘁ : Cᴹᵒᵖ) ≅ mop ((Iᘁ : C) ⊗ modular k C)) := by
  obtain ⟨i⟩ := modular_reverse k C
  exact ⟨(tensorIso (h.dualIso (ᘁI : C) (Iᘁ : C)) i).mop⟩

variable [BraidedCategory C] {H : C} [HopfObj H]
    {I : C} (d : Integral (braided H).augmentation I)
    {χ : Mon.mk H ⟶ Mon.trivial C} (w : d.Character χ)

include w in
theorem left_formula :
    letI := FiniteMultitensorCategory.reverseTensor k C
    letI := (leftData H).modules k
    Nonempty (modular k (RightModules (mop H)) ≅
      (restrictCharacter _ (leftFunction χ)).obj (mop ((Iᘁ : C) ⊗ modular k C))) := by
  let := antipode_iso k H
  obtain ⟨i⟩ := reversed_object k ((braided H).integral_invertible k d)
  let := FiniteMultitensorCategory.reverseTensor k C
  obtain ⟨j⟩ := (leftData H).formula_of_character k (leftIntegral d) (left_character d w)
  exact ⟨j ≪≫ (restrictCharacter _ (leftFunction χ)).mapIso i⟩

theorem left_function_eq [IsIso 𝒮[H]] :
    leftFunction χ = (leftData H).augmentation ↔ χ = (braided H).augmentation := by
  constructor
  · intro h
    apply Mon.Hom.ext
    apply (cancel_epi 𝒮[H]).mp
    change 𝒮[H] ≫ χ.hom = 𝒮[H] ≫ ε[H]
    rw [HopfObj.antipode_counit]
    exact congrArg (fun f => f.hom.unmop) h
  · rintro rfl
    apply Mon.Hom.ext
    exact congrArg Quiver.Hom.mop (HopfObj.antipode_counit H)

include w in
theorem left_unimodular :
    letI := FiniteMultitensorCategory.reverseTensor k C
    letI := (leftData H).modules k
    Nonempty (modular k (RightModules (mop H)) ≅ 𝟙_ (RightModules (mop H))) ↔
      Nonempty (I ≅ modular k C) ∧ χ = (braided H).augmentation := by
  let := antipode_iso k H
  obtain ⟨i⟩ := modular_reverse k C
  let := FiniteMultitensorCategory.reverseTensor k C
  rw [(leftData H).unimodular k (leftIntegral d) (left_character d w),left_function_eq]
  exact and_congr ⟨fun ⟨j⟩ => ⟨j.unmop ≪≫ i⟩,fun ⟨j⟩ => ⟨(j ≪≫ i.symm).mop⟩⟩ Iff.rfl

end CatLib.CentralHopf
