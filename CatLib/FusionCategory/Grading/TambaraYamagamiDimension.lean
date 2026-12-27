/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:22:29 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SimpleStabilizer
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.Dimension.Commuting
public import CatLib.TensorCategory.Crossed.Faithful
public import Mathlib.Data.ZMod.Basic

/-! # Dimensions for generalized Tambara–Yamagami categories

Compare the two gradings by parity and by universal degrees. In a
nondegenerate braided category the centralizer of the even component
has dimension two. This gives the order of the common stabilizer in
Natale, arXiv:1110.1686, Lemma 5.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib

set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k
local notation "γ" => fusionUniversalGrading k C
local notation "P" => ClosedSimpleClasses.invertibles k C

/-- The dimension of a subcategory supported on invertibles is its rank. -/
theorem ClosedSimpleClasses.fpDim_eq_card_of_invertible (S : ClosedSimpleClasses k C)
    (inv : ∀ i, S.mem i → IsTensorInvertible i.rep) :
    S.fpDim = ((Finset.univ.filter S.mem).card : ℝ) := by
  rw [S.fpDim_eq_sum]
  have e : ∀ i ∈ Finset.univ.filter S.mem, fusionFPDim k i.rep ^ 2 = 1 := by
    intro i hi
    rw [fusionFPDim_rep_of_invertible k i (inv i (Finset.mem_filter.mp hi).2), one_pow]
  rw [Finset.sum_congr rfl e]
  simp

namespace HasGeneralizedTambaraYamagamiRules

variable (h : HasGeneralizedTambaraYamagamiRules C)
include h

/-- Parity is a faithful grading by `ℤ/2`. Its neutral part is precisely
the subcategory of invertible simples and their sums. -/
theorem parity_grading :
    ∃ δ : FusionGrading k C (Multiplicative (ZMod 2)), δ.IsFaithful ∧
      δ.neutralClasses = (P) := by
  let odd : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have two : odd * odd = 1 := by decide
  have ne : odd ≠ 1 := by decide
  have closed {i j l : SimpleClass C} (hi : (P).mem i) (hj : (P).mem j)
      (hl : (B).Occurs i j l) : (P).mem l := by
    apply (P).mul i j l hi hj
    exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ((fusion_coeff_ne_zero_iff k i j l).mp hl))
  let δ : FusionGrading k C (Multiplicative (ZMod 2)) := {
    degree i := if (P).mem i then 1 else odd
    mul_degree i j l hl := by
      by_cases hi : (P).mem i <;> by_cases hj : (P).mem j
      · simp [hi, hj, closed hi hj hl]
      · have hn : ¬ (P).mem l :=
          fun he => hj (closed ((P).dual i hi) he (((B).occurs_left_dual i j l).mp hl))
        simp [hi, hj, hn]
      · have hn : ¬ (P).mem l :=
          fun he => hi (closed he ((P).dual j hj) (((B).occurs_right_dual i j l).mp hl))
        simp [hi, hj, hn]
      · have hp := h.product i.rep j.rep inferInstance inferInstance hi hj
        rw [← ClosedSimpleClasses.invertibles_property k C] at hp
        have he : (P).mem l := hp l ((fusion_coeff_ne_zero_iff k i j l).mp hl)
        simp [hi, hj, he, two] }
  refine ⟨δ, ?_, ?_⟩
  · intro g
    have cases : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = odd := by decide
    rcases cases g with rfl | rfl
    · exact ⟨fusionUnitClass k, δ.degree_unit⟩
    · have ex : ∃ i, ¬ (P).mem i := by
        by_contra! all
        apply h.nonpointed
        intro X hX
        have inv : IsTensorInvertible (SimpleClass.of X).rep := all _
        exact inv.of_iso (SimpleClass.repOfIso X)
      obtain ⟨i, hi⟩ := ex
      exact ⟨i, ite_eq_right hi⟩
  · apply SetLike.ext
    intro i
    change (if (P).mem i then 1 else odd) = 1 ↔ (P).mem i
    simp [ne]

/-- Parity gives `FPdim C = 2 FPdim C_pt`. -/
theorem global_eq_twice_pointed :
    fusionGlobalFPDim (C := C) k = 2 * (P).fpDim := by
  obtain ⟨δ, hf, e⟩ := h.parity_grading k
  simpa only [e, Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat] using
    δ.faithful_iff_fpDim.mp hf

/-- The square of a noninvertible dimension is the dimension of the
neutral component of the universal grading. -/
theorem fpDim_sq_eq_neutral {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    fusionFPDim k i.rep ^ 2 = (γ).neutralClasses.fpDim := by
  rw [(γ).fpDim_neutralClasses, ← (B).componentFPDim_eq_neutral (γ)
    (fusionBasedRingData_isFusion k).2 (fusionUniversalGrading_faithful k C) ((γ).degree i)]
  unfold BasedRingData.componentFPDim
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, fusionFPDim_eq_basedRing, fusionObjectClass_rep]
    rfl
  · intro j _ hj
    exact ite_eq_right (fun he => hj (h.eq_of_degree_eq k hi he.symm).symm)
  · simp

/-- The common stabilizer has cardinality `FPdim(X)²`. -/
theorem fpDim_sq_eq_stabilizer_card {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    fusionFPDim k i.rep ^ 2 =
      ((Finset.univ.filter (ClosedSimpleClasses.leftStabilizer k i.rep).mem).card : ℝ) := by
  have e : (γ).neutralClasses = ClosedSimpleClasses.leftStabilizer k i.rep :=
    SetLike.ext (fun g => h.degree_one_iff_stabilizer k hi g)
  rw [h.fpDim_sq_eq_neutral k hi, e]
  exact ClosedSimpleClasses.fpDim_eq_card_of_invertible k _ (fun _ hg => hg.1)

/-- The universal group order satisfies `|U(C)| |Γ| = 2 |G(C)|`. -/
theorem universalCard_mul_stabilizer_card {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    Nat.card (fusionUniversalGradingGroup k C) *
      (Finset.univ.filter (ClosedSimpleClasses.leftStabilizer k i.rep).mem).card =
      2 * (Finset.univ.filter (P).mem).card := by
  let := fusionUniversalGradingGroup_finite k C
  let := Fintype.ofFinite (fusionUniversalGradingGroup k C)
  have e := (γ).faithful_iff_fpDim.mp (fusionUniversalGrading_faithful k C)
  rw [h.global_eq_twice_pointed k, ← h.fpDim_sq_eq_neutral k hi,
    h.fpDim_sq_eq_stabilizer_card k hi,
    ClosedSimpleClasses.fpDim_eq_card_of_invertible k (P) (fun _ hg => hg)] at e
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast e.symm

attribute [local instance] Abelian.hasFiniteBiproducts
variable [CharZero k] [BraidedCategory C]

/-- In the nondegenerate case `C_ad = (C_pt)′` has dimension two. -/
theorem neutral_fpDim_two (nd : IsMugerNondegenerate C) : (γ).neutralClasses.fpDim = 2 := by
  let := BraidedFusionCategory.ofExisting k C
  have e : (P).centralizer.property = (γ).neutralClasses.property := by
    rw [ClosedSimpleClasses.centralizer, centralizerClasses_property,
      ClosedSimpleClasses.invertibles_property, (adjoint_pointed_centralizers (k := k) nd).2,
      ← fusionUniversalGrading_neutral k C]
    rfl
  have eq : (P).centralizer = (γ).neutralClasses :=
    le_antisymm ((ClosedSimpleClasses.property_le_iff ..).mp e.le)
      ((ClosedSimpleClasses.property_le_iff ..).mp e.ge)
  have dim := (P).fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rw [eq, h.global_eq_twice_pointed k, mul_comm (2 : ℝ)] at dim
  exact mul_left_cancel₀ (P).fpDim_pos.ne' dim

/-- The only noninvertible dimension in the nondegenerate case is `√2`. -/
theorem fpDim_sq_two (nd : IsMugerNondegenerate C) {i : SimpleClass C}
    (hi : ¬ IsTensorInvertible i.rep) : fusionFPDim k i.rep ^ 2 = 2 :=
  (h.fpDim_sq_eq_neutral k hi).trans (h.neutral_fpDim_two k nd)

end HasGeneralizedTambaraYamagamiRules
end CatLib
