/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:08:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DoubleCosetIndex
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.FusionCategory.Frobenius.IndexArithmetic
public import CatLib.FusionCategory.Sphericalization.DimensionPairSearch
public import CatLib.NumberTheory.OstrikDNumber

/-! # Removing the unit coset in Corollary 10.9 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open scoped Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)

/-- For a proper subcategory the non-unit cosets have total normalized
mass equal to the index minus one. -/
theorem fpIndex_sub_one_mem (proper : E ≠ ⊤) : E.fpIndex - 1 ∈ indexValues := by
  let s := Finset.univ.filter fun i : SimpleClass C => ¬ E.mem i
  have ne : s.Nonempty := by
    by_contra h
    apply proper
    apply top_unique
    intro i _
    exact by_contra fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have st : let := RestrictAction.action E.property.ι C
            IsActionStableSet E.Category (s : Set (SimpleClass C)) := by
    intro act i j hi ij
    let := regularLinearModuleCategory (C := C) ℂ
    let := restriction_linear (M := C) E
    have ex : IsExactModuleAction E.Category C := fun _ _ _ => FusionCategory.projective ℂ _
    obtain ⟨U, Z, f, p, mf, ep⟩ := ij.symm ℂ ex
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj => (Finset.mem_filter.mp hi).2 ?_⟩
    have sub : E.property (U.obj ⊗ j.rep) :=
      ObjectProperty.prop_tensor U.property ((E.simple_rep j).mpr hj)
    exact (E.simple_rep i).mp (E.property.prop_of_epi p (E.property.prop_of_mono f sub))
  have mass : E.fpDim + fpMass s = fusionGlobalFPDim (C := C) ℂ := by
    rw [E.fpDim_eq_sum, fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))]
    exact Finset.sum_filter_add_sum_filter_not _ E.mem (fun i => fusionFPDim ℂ i.rep ^ 2)
  rw [ClosedSimpleClasses.fpIndex, ← mass, add_div, div_self E.fpDim_pos.ne', add_sub_cancel_left]
  exact stable_index E ne st

/-- The trigonometric reduction for the entire open range in Corollary 10.9. -/
theorem fpIndex_lt_five (proper : E ≠ ⊤) (small : E.fpIndex < 5) :
    ∃ n : ℕ, 3 ≤ n ∧ E.fpIndex = 1 + 4 * Real.cos (Real.pi / n) ^ 2 := by
  obtain ⟨n, hn, e⟩ := (fpIndex_sub_one_mem E proper).1.jones (by linarith)
  exact ⟨n, hn, by linarith⟩

/-- The explicit FP list through four does not require the d-number argument. -/
theorem fpIndex_le_four (small : E.fpIndex ≤ 4) :
    E.fpIndex = 1 ∨ E.fpIndex = 2 ∨ E.fpIndex = 3 ∨
    E.fpIndex = (5 + Real.sqrt 5) / 2 ∨ E.fpIndex = 4 := by
  by_cases proper : E = ⊤
  · exact .inl (E.fpIndex_eq_one_iff.mpr proper)
  obtain ⟨n, hn, eq⟩ := fpIndex_lt_five E proper (by linarith)
  have hn' : n ≤ 6 := by
    by_contra! h
    have h6 : (6 : ℝ) < n := by exact_mod_cast h
    have lt := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi / n by positivity)
      (show Real.pi / 6 ≤ Real.pi by linarith [Real.pi_pos])
      (div_lt_div_of_pos_left Real.pi_pos (by norm_num) h6)
    rw [Real.cos_pi_div_six] at lt
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  interval_cases n
  · norm_num [Real.cos_pi_div_three] at eq
    exact .inr (.inl eq)
  · norm_num [Real.cos_pi_div_four] at eq
    exact .inr (.inr (.inl (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])))
  · norm_num [Real.cos_pi_div_five] at eq
    exact .inr (.inr (.inr (.inl (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]))))
  · norm_num [Real.cos_pi_div_six] at eq
    exact .inr (.inr (.inr (.inr (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]))))

theorem fpIndex_isDNumber : IsDNumber (E.fpIndex : ℂ) := by
  let := SimpleClass.fintype ℂ E.Category
  have a := IntrinsicSphericalization.globalFPDim_isDNumber (C := C)
  have b := IntrinsicSphericalization.globalFPDim_isDNumber (C := E.Category)
  have i : IsIntegral ℤ (E.fpIndex : ℂ) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr E.fpIndex_isIntegral
  rw [ClosedSimpleClasses.fpIndex, Complex.ofReal_div] at i ⊢
  exact a.div b i

/-- Corollary 10.9, the complete list of possible FP indices through five.
The only nonintegral candidate strictly above four is 3 + √3. -/
theorem corollary10_9_fp (small : E.fpIndex ≤ 5) :
    E.fpIndex = 1 ∨ E.fpIndex = 2 ∨ E.fpIndex = 3 ∨
    E.fpIndex = (5 + Real.sqrt 5) / 2 ∨ E.fpIndex = 4 ∨
    E.fpIndex = 3 + Real.sqrt 3 ∨ E.fpIndex = 5 := by
  rcases le_or_gt E.fpIndex 4 with h | h
  · have := fpIndex_le_four E h
    tauto
  rcases small.eq_or_lt with e | lt
  · exact .inr (.inr (.inr (.inr (.inr (.inr e)))))
  have proper : E ≠ ⊤ := fun he => by linarith [E.fpIndex_eq_one_iff.mpr he]
  have e := IndexDivisors.exceptional (fpIndex_sub_one_mem E proper).1 h lt (fpIndex_isDNumber E)
  exact .inr (.inr (.inr (.inr (.inr (.inl e)))))

end CatLib.Frobenius.Local
