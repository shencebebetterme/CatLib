/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:46:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentTower
public import CatLib.FusionCategory.Dimension.Commuting

/-!
# Weak integrality of weakly group-theoretical fusion categories

For EGNO Remark 9.8.2, descend along the universal grading in a nilpotent
Morita partner. The neutral component has strictly smaller support unless
the subcategory consists of sums of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
open scoped Classical

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]

set_option backward.isDefEq.respectTransparency false

namespace ClosedSimpleClasses
variable [Fintype (SimpleClass C)]
attribute [local instance] fusionCategory Abelian.hasFiniteBiproducts

/-- The dimension is the product of the orders of successive universal gradings. -/
theorem exists_nat_fpDim_of_nilpotent (S : ClosedSimpleClasses k C) (nil : IsNilpotentFusion C) :
    ∃ m : ℕ, S.fpDim = m := by
  let : Finite (ClosedSimpleClasses k C) :=
    Finite.of_injective (fun A => (A : Set (SimpleClass C))) SetLike.coe_injective
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    let := SimpleClass.fintype k S.Category
    let U := fusionUniversalGradingGroup k S.Category
    cases subsingleton_or_nontrivial U
    case inl =>
      have eq : S = trivial k := by
        apply le_antisymm _ S.trivial_le
        apply (S.property_le_iff _).mp
        rw [S.property_eq_units_of_trivial_grading nil]
        exact fun X hx => (trivial_property X).mpr hx
      exact ⟨1, by rw [eq, fpDim_trivial, Nat.cast_one]⟩
    case inr =>
      let : Finite U := fusionUniversalGradingGroup_finite k S.Category
      let := Fintype.ofFinite U
      let d := fusionUniversalGrading k S.Category
      have eq := S.neutral_fpDim d (fusionUniversalGrading_faithful k S.Category)
      have smaller : S.neutralLabels d < S := by
        refine lt_of_le_of_ne (fun _ ⟨hi, _⟩ => hi) ?_
        intro e
        rw [e] at eq
        have card : (1 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.one_lt_card
        exact (lt_mul_of_one_lt_left S.fpDim_pos card).ne eq
      obtain ⟨m, hm⟩ := ih _ smaller
      exact ⟨Fintype.card U * m, by rw [eq, hm, Nat.cast_mul]⟩

end ClosedSimpleClasses

theorem IsNilpotentFusion.weaklyIntegral (nil : IsNilpotentFusion C) :
    IsWeaklyIntegralFusion (C := C) k := by
  let := SimpleClass.fintype k C
  obtain ⟨m, hm⟩ := (⊤ : ClosedSimpleClasses k C).exists_nat_fpDim_of_nilpotent nil
  exact ⟨m, by rw [Int.cast_natCast, ← hm, ClosedSimpleClasses.fpDim_top]⟩

/-- A weakly group-theoretical fusion category has integral global FP dimension. -/
theorem IsWeaklyGroupTheoreticalFusion.weaklyIntegral [CharZero k]
    (h : IsWeaklyGroupTheoreticalFusion k C) : IsWeaklyIntegralFusion (C := C) k := by
  obtain ⟨D, nil, centers⟩ := h
  obtain ⟨E⟩ := centers.nonempty_linearBraidedEquivalence
  unfold IsWeaklyIntegralFusion
  rw [globalFPDim_of_center_equivalence k E.equiv]
  exact nil.weaklyIntegral

end CatLib
