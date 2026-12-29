/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:19:22 +08:00
-/
module

public import CatLib.Classification.RankFive.IntegralSubcategory
public import CatLib.Classification.RankFour.GradingDescent
public import CatLib.FusionCategory.Sphericalization.WeakIntegrality
public import CatLib.FusionCategory.Grading.InvertibleGenerators
public import CatLib.TensorCategory.Crossed.Faithful
public import CatLib.FusionCategory.NearIntegral.Spherical
public import CatLib.FusionCategory.MugerModular

/-! # Sphericality for rank five with nontrivial grading

A neutral component of rank two or three is weakly integral. Otherwise
one of the components is a singleton, which forces weak integrality as
well. In a nondegenerate braided category a nontrivial invertible gives
a nontrivial grading without any assumption of a twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

section Grading
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5) {G : Type*} [Group G] [Fintype G] [Nontrivial G]
  (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)

include rank hf

theorem weaklyIntegral_of_grading : IsWeaklyIntegralFusion (C := C) ℂ := by
  let p (i : SimpleClass C) := γ.degree i = 1
  by_cases small : Fintype.card {i // p i} ≤ 1
  · have one := Fintype.card_le_one_iff_subsingleton.mp small
    apply RankFour.weaklyIntegral_of_singleton_component γ hf (fusionUnitClass ℂ)
    intro i h
    exact congrArg Subtype.val (one.elim (⟨i,h.trans γ.degree_unit⟩ : {j // p j}) ⟨_,γ.degree_unit⟩)
  by_cases large : 4 ≤ Fintype.card {i // p i}
  · have one : Subsingleton {i // ¬ p i} := by
      apply Fintype.card_le_one_iff_subsingleton.mp
      rw [Fintype.card_subtype_compl]
      omega
    obtain ⟨g,ng⟩ := exists_ne (1 : G)
    obtain ⟨i,hi⟩ := hf g
    apply RankFour.weaklyIntegral_of_singleton_component γ hf i
    intro j h
    exact congrArg Subtype.val (one.elim (⟨j,fun p => ng ((h.trans hi).symm.trans p)⟩ : {l // ¬ p l}) ⟨i,fun p => ng (hi.symm.trans p)⟩)
  have h : Nat.card (SimpleClass γ.neutralClasses.Category) = Fintype.card {i // p i} := by
    rw [Nat.card_congr γ.neutralClasses.simpleEquiv]
    exact Nat.card_eq_fintype_card (α := {i // p i})
  obtain ⟨n, hn⟩ := weaklyIntegral_subcategory rank γ.neutralClasses (by omega)
  refine ⟨Fintype.card G * n, ?_⟩
  rw [γ.faithful_iff_fpDim.mp hf, show γ.neutralClasses.fpDim = (n : ℝ) from hn]
  push_cast
  rfl

theorem spherical_of_grading : AdmitsSphericalStructure C :=
  BalancedCover.spherical_of_weaklyIntegral C (weaklyIntegral_of_grading rank γ hf)

end Grading

section Braided
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5) (nd : IsMugerNondegenerate C)

include rank nd in
theorem weaklyIntegral_of_units [Nontrivial (Skeleton C)ˣ] :
    IsWeaklyIntegralFusion (C := C) ℂ := by
  obtain ⟨e⟩ := universal_invertibles ℂ nd
  let := fusionUniversalGradingGroup_finite ℂ C
  let := Fintype.ofFinite (fusionUniversalGradingGroup ℂ C)
  let := e.toEquiv.nontrivial
  exact weaklyIntegral_of_grading rank _ (fusionUniversalGrading_faithful ℂ C)

include rank nd in
/-- Nontrivial proper fusion subcategories suffice for sphericality in nondegenerate rank five. -/
theorem spherical_of_subcategory (S : ClosedSimpleClasses ℂ C)
    (nt : S ≠ ClosedSimpleClasses.trivial ℂ) (proper : S ≠ ⊤) :
    AdmitsSphericalStructure C := by
  have lo : 1 < Nat.card (SimpleClass S.Category) := by
    rw [Nat.card_congr S.simpleEquiv, Nat.card_eq_fintype_card]
    by_contra! h
    have one := Fintype.card_le_one_iff_subsingleton.mp h
    exact nt (le_antisymm (fun i hi => congrArg Subtype.val
      (one.elim (⟨i,hi⟩ : S.Label) ⟨_,S.unit⟩)) S.trivial_le)
  have hi := S.rank_lt_of_ne_top proper
  rw [Nat.card_eq_fintype_card (α := SimpleClass C), rank] at hi
  by_cases small : Nat.card (SimpleClass S.Category) ≤ 3
  · have := invertible_of_subcategory rank S (by omega)
    exact BalancedCover.spherical_of_weaklyIntegral C (weaklyIntegral_of_units rank nd)
  have four : Fintype.card {i // S.mem i} = 4 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr S.simpleEquiv]
    omega
  have one : Fintype.card {i // ¬ S.mem i} = 1 := by
    rw [Fintype.card_subtype_compl, four, rank]
  obtain ⟨⟨x,hx⟩, unique⟩ := Fintype.card_eq_one_iff.mp one
  have near : IsNearIntegralAt ℂ x := by
    refine ⟨S,fun i => ⟨fun h e => hx (e ▸ h),fun ne => ?_⟩⟩
    by_contra missing
    exact ne (congrArg Subtype.val (unique ⟨i,missing⟩))
  exact near.spherical_and_pseudoUnitary_conjugate.1

end Braided
end CatLib.RankFive
