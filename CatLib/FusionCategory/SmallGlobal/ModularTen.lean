/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:53:53 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenMixed

/-! # Nonsimplicity and the modular classification at dimension ten -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical goldenRatio IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
  fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "R" => Real.sqrt 5
local notation "A" => ((5 + Real.sqrt 5)/2)


theorem pointed_prime_subcategory (pt : IsPointedTensorCategory (C := C)) {p : ℕ}
    (prime : p.Prime) (div : p ∣ Fintype.card L) :
    ∃ S : ClosedSimpleClasses ℂ C, S.fpDim = p := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  let e := simpleClassEquivTensorUnits pt
  let := Fintype.ofEquiv _ e
  let := Fact.mk prime
  obtain ⟨H,card⟩ : ∃ H : Subgroup (Skeleton C)ˣ, Nat.card H = p := by
    have hd : p^1 ∣ Nat.card (Skeleton C)ˣ := by
      rw [← Nat.card_congr e,Nat.card_eq_fintype_card,pow_one]
      exact div
    simpa using Sylow.exists_subgroup_card_pow_prime (G := (Skeleton C)ˣ) p (n := 1) hd
  have unit : e (fusionUnitClass ℂ) = 1 := by
    apply Units.ext
    change toSkeleton (fusionUnitClass ℂ).rep = 1
    rw [Skeleton.one_eq]
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso ℂ⟩
  let S := ClosedSimpleClasses.ofTensorClosed (C := C) ℂ (fun i => e i ∈ H)
    (by rw [unit];exact H.one_mem) (by
      intro i j l hi hj m
      have prod : e l = e i * e j := by
        apply Units.ext
        change toSkeleton l.rep = toSkeleton i.rep * toSkeleton j.rep
        rw [← Skeleton.toSkeleton_tensorObj]
        apply toSkeleton_eq_toSkeleton_iff.mpr
        obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
          (show 0 < Module.finrank ℂ (l.rep ⟶ i.rep ⊗ j.rep) from Nat.pos_of_ne_zero m)
        let : (tensorLeft i.rep).IsEquivalence := (pt i.rep inferInstance).isEquivalence_tensorLeft
        let : Simple (i.rep ⊗ j.rep) := simple_obj (tensorLeft i.rep) j.rep
        let := isIso_of_hom_simple hf
        exact ⟨asIso f⟩
      rw [prod]
      exact H.mul_mem hi hj)
  refine ⟨S,?_⟩
  have size : Fintype.card {i // S.mem i} = p := by
    rw [← Nat.card_eq_fintype_card,← card]
    exact Nat.card_congr (e.subtypeEquiv (p := S.mem) (q := fun x => x ∈ H) fun _ => Iff.rfl)
  rw [S.fpDim_eq_sum]
  simp only [fun i => fusionFPDim_rep_of_invertible ℂ i (pt _ inferInstance),one_pow,
    Finset.sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype,size]

variable (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (10:ℂ))
include hs dim

/-- Yu, Theorem 4.12, without nondegeneracy. -/
theorem not_simple_ten :
    ∃ S : ClosedSimpleClasses ℂ C, ClosedSimpleClasses.trivial ℂ < S ∧ S < ⊤ ∧
      (S.fpDim = 2 ∨ S.fpDim = A) := by
  have data : ∃ S : ClosedSimpleClasses ℂ C, (S.fpDim = 2 ∨ S.fpDim = A) ∧
      10 ≤ fusionGlobalFPDim (C := C) ℂ := by
    by_cases hw : IsWeaklyIntegralFusion (C := C) ℂ
    · have fp : fusionGlobalFPDim (C := C) ℂ = 10 := by exact_mod_cast (weak_eq P hs hw).trans dim
      by_cases pt : IsPointedTensorCategory (C := C)
      · have card := (pointed_iff_globalFPDim_eq_rank ℂ).mp pt
        have n : Fintype.card L = 10 := by exact_mod_cast card.symm.trans fp
        obtain ⟨S,h⟩ := pointed_prime_subcategory pt Nat.prime_two (by rw [n];decide)
        exact ⟨S,.inl (by simpa using h),fp.ge⟩
      exact ⟨invertibles ℂ C,.inl (two_units (by decide : Nat.Prime 5) (by decide)
        (by norm_num;exact fp) pt),fp.ge⟩
    obtain ⟨h⟩ := ten_mixed P hs dim hw
    exact ⟨h.first,.inr h.left.size,by rw [h.perron];linarith [Real.sqrt_nonneg 5]⟩
  obtain ⟨S,s,le⟩ := data
  have lo : 0 ≤ R := Real.sqrt_nonneg _
  have hi : R < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  refine ⟨S,lt_of_le_of_ne (trivial_le _) ?_,lt_top_iff_ne_top.mpr ?_,s⟩
  · intro e
    rw [← e,fpDim_trivial] at s
    rcases s with s|s <;> linarith
  intro e
  rw [e,fpDim_top] at s
  rcases s with s|s <;> linarith

attribute [local instance] ClosedSimpleClasses.ExactFactorization.subBraided subLabels

/-- Yu, Lemma 4.11 and the modular case of Corollary 4.13.
The Perron dimension and the two splittings follow from nonpointedness. -/
theorem modular_ten (nd : IsMugerNondegenerate C) :
    IsPointedTensorCategory (C := C) ∨
      ∃ h : MixedTen P, IsMugerNondegenerate h.second.centralizer.Category := by
  by_cases hw : IsWeaklyIntegralFusion (C := C) ℂ
  · left
    by_contra np
    have val : fusionGlobalFPDim (C := C) ℂ = ((2*5 : ℕ):ℝ) := by
      apply Complex.ofReal_injective
      rw [weak_eq P hs hw,dim]
      norm_num
    have e := (isMugerNondegenerate_iff_centralizer_top ℂ).mp nd
    rw [centralizer,property_top] at e
    have ne : centralizerClasses ℂ (⊤ : ObjectProperty C) ≠ ⊤ := by
      intro h
      have t := congrArg ClosedSimpleClasses.fpDim e
      rw [h,fpDim_top,fpDim_trivial,val] at t
      norm_num at t
    have u := two_units (by decide : Nat.Prime 5) (by decide) val np
    rw [← center_eq (by decide : Nat.Prime 5) (by decide) val np ne,e,fpDim_trivial] at u
    norm_num at u
  obtain ⟨h⟩ := ten_mixed P hs dim hw
  exact .inr ⟨h,h.modular.mpr nd⟩

end CatLib.SmallGlobal
