/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:09:10 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InvertibleCharacters
public import CatLib.FusionCategory.Grading.TensorOrder

/-! # Simple generators and invertibles in nondegenerate braided categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "U" => fusionUniversalGradingGroup k C
variable (nd : IsMugerNondegenerate C)

include nd in
/-- The choice of self-duality of the finite abelian group of invertibles
makes this identification noncanonical. -/
theorem universal_invertibles : Nonempty (U ≃* (Skeleton C)ˣ) := by
  let := FusionCategory.simpleUnit (C := C) k
  let := finite_tensorUnits (C := C)
  obtain ⟨d⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Skeleton C)ˣ k
  exact ⟨((fusionUniversalGrading_isUniversal k C).invertibleCharacterEquiv nd).trans d⟩

include nd in
/-- Natale 4.9(i), with nondegeneracy alone in place of a modular structure. -/
theorem IsTensorGenerator.invertibles_cyclic {X : C} [Simple X] (h : IsTensorGenerator X) :
    IsCyclic (Skeleton C)ˣ ∧ Nat.card (Skeleton C)ˣ ∣ simpleTensorOrder k X ∧
      (Nonempty (Xᘁ ≅ X) → Nat.card (Skeleton C)ˣ = 1 ∨ Nat.card (Skeleton C)ˣ = 2) := by
  obtain ⟨e⟩ := universal_invertibles k nd
  let : IsCyclic U := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_,h.zpowers_degree k⟩
  rw [← Nat.card_congr e.toEquiv]
  exact ⟨isCyclic_of_surjective e e.surjective,h.universalCard_dvd k,
    fun sd => h.card_of_selfDual k sd.some⟩

include nd k in
/-- Natale 4.9(ii), combined with the necessary condition. -/
theorem exists_simple_generator_iff_invertibles_cyclic (nil : IsNilpotentFusion C) :
    (∃ X : C, Simple X ∧ IsTensorGenerator X) ↔ IsCyclic (Skeleton C)ˣ := by
  obtain ⟨e⟩ := universal_invertibles k nd
  rw [exists_simple_tensorGenerator_iff_isCyclic k nil]
  exact ⟨fun _ => isCyclic_of_surjective e e.surjective,
    fun _ => isCyclic_of_surjective e.symm e.symm.surjective⟩

end CatLib
