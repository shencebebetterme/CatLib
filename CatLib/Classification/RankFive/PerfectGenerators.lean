/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:24:12 +08:00
-/
module

public import CatLib.Classification.RankFour.IntegralUnit
public import CatLib.Classification.RankFive.IntegralSubcategory
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Dimension.MoritaIntegrality
public import CatLib.FusionCategory.NearIntegral.Basic
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # Generation in perfect rank five

Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§11, Lemma 11.1, pp. 20–21. Rank four is handled by the actual
classification in rank four. To detect rational dimensions we apply
generation to the integral fusion subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
set_option quotPrecheck false
local notation "d" => (fun i : SimpleClass C => fusionFPDim ℂ i.rep)
local notation "N" => (fun i j k : SimpleClass C => fusionMultiplicity ℂ i.rep j.rep k.rep)

open IntrinsicSphericalization
attribute [local instance] ClosedSimpleClasses.fusionCategory

omit [Fintype (SimpleClass C)] in
/-- In a perfect category the tensor unit is the only simple of dimension one. -/
theorem perfect_one_lt (perfect : Subsingleton (Skeleton C)ˣ)
    (i : I) (hi : i ≠ o) : 1 < d i := by
  have lower := one_le_fusionFPDim_sq ℂ i
  have pos := fusionFPDim_rep_pos ℂ i
  by_contra! h
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ i (by nlinarith)
  exact not_nontrivial_iff_subsingleton.mpr perfect (nontrivial_units_of_label i hi inv)

variable (rank : Fintype.card (SimpleClass C) = 5)
include rank

/-- A proper rank-four subcategory is integral by near-integrality of the complement. -/
theorem four_subcategory_line (S : ClosedSimpleClasses ℂ C)
    (four : Fintype.card S.Label = 4) :
    ∃ j : I, j ≠ o ∧ IsTensorInvertible j.rep ∧ S.mem j := by
  obtain ⟨x,mem⟩ := near_of_four rank S four
  have near : IsNearIntegralAt ℂ x := ⟨_,mem⟩
  have int (i : SimpleClass S.Category) : ∃ n : ℤ, fusionFPDim ℂ i.rep = n := by
    rw [S.fpDim_obj,← fusionFPDim_iso ℂ (S.underlyingRepIso i)]
    exact ⟨_,(near.fusion_natural ((mem _).mp (S.simpleEquiv i).property)).trans
      (Int.cast_natCast _).symm⟩
  obtain ⟨i,ne,inv⟩ := RankFour.invertible_of_integer_dimensions
    (by rw [Nat.card_congr S.simpleEquiv,Nat.card_eq_fintype_card,four]) int
  exact line_of_subcategory S i ne inv

variable (perfect : Subsingleton (Skeleton C)ˣ)
include perfect

/-- Each nonunit simple generates a perfect category of rank five. -/
theorem perfect_closed (S : ClosedSimpleClasses ℂ C)
    (i : I) (hi : i ≠ o) (mem : S.mem i) : S = ⊤ := by
  apply top_unique
  intro j _
  by_contra outside
  have lo : 1 < Fintype.card S.Label := Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨⟨i,mem⟩,⟨_,S.unit⟩,fun e => hi (congrArg Subtype.val e)⟩
  have small : Fintype.card S.Label < 5 :=
    (Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun s => by obtain ⟨a,rfl⟩ := s j; exact outside a.property)).trans_eq rank
  apply not_nontrivial_iff_subsingleton.mpr perfect
  by_cases four : Fintype.card S.Label = 4
  · obtain ⟨a,ne,inv,_⟩ := four_subcategory_line rank S four
    exact nontrivial_units_of_label a ne inv
  apply invertible_of_subcategory rank S
  rw [Nat.card_congr S.simpleEquiv,Nat.card_eq_fintype_card]
  omega

/-- The intrinsic dimension field of degree at least two precludes a rational
nonunit dimension, regardless of whether an initial pivot was given. -/
theorem perfect_irrational_of_degree (deg : 2 ≤ Module.finrank ℚ (dimensionField C))
    (i : I) (hi : i ≠ o) : Irrational (d i) := by
  rintro ⟨q,hq⟩
  have top := perfect_closed rank perfect (integralClasses ℂ C) i hi
    (integral_fpDim_of_rat ℂ q hq.symm)
  have int (j : I) : ∃ n : ℤ, fusionFPDim ℂ j.rep = n := by
    change (integralClasses ℂ C).mem j
    rw [top]
    trivial
  choose n hn using int
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := by
    exact ⟨∑ j, n j ^ 2,by rw [fusionGlobalFPDim_eq_sum]; simp [hn]⟩
  have pu := pseudoUnitary_of_weaklyIntegral weak
  have field : dimensionField C = ⊥ := by
    apply bot_unique
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    rw [simpleDimension_eq_fpDim_of_pseudoUnitary pu,hn,Complex.ofReal_intCast]
    exact IntermediateField.intCast_mem _ _
  rw [field,IntermediateField.finrank_bot] at deg
  omega

end CatLib.RankFive
