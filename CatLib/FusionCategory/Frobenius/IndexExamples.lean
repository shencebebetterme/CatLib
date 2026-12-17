/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:22:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallSubcategoryIndex
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionRing.RankThree.SmallDimension
public import CatLib.Models.GradedVec.Twist.Dimension
public import CatLib.Models.Fibonacci.Fusion
public import CatLib.Models.EvenE6.Fusion

/-! # Realization of the subcategory index list (Corollary 10.9)

The examples are complex fusion categories with their associators, including
the pointed part of the recoupling model of the even E₆ category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

def IsSubcategoryIndex (x : ℝ) : Prop :=
  ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C)
    (_ : Fintype (SimpleClass C)) (E : ClosedSimpleClasses ℂ C), E.fpIndex = x

theorem index_of_global (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] :
    IsSubcategoryIndex (fusionGlobalFPDim (C := C) ℂ) := by
  let := SimpleClass.fintype ℂ C
  refine ⟨C, inferInstance, inferInstance, inferInstance, ClosedSimpleClasses.trivial ℂ, ?_⟩
  rw [ClosedSimpleClasses.fpIndex, ClosedSimpleClasses.fpDim_trivial, div_one]

/-- Every positive integer occurs in a cyclic pointed category. -/
theorem cyclic_index (n : ℕ) [NeZero n] : IsSubcategoryIndex n := by
  let G := Multiplicative (ZMod n)
  let ω := fun _ _ _ : G => (1 : ℂˣ)
  have h : IsAssociatorCocycle ω := by intro a b c d; simp [ω]
  have eq := TwistedGradedVec.globalFPDim h
  have card : Fintype.card G = n := by simp [G, ZMod.card]
  rw [card] at eq
  exact eq ▸ index_of_global (TwistedGradedVec ω h)

open Fibonacci in
theorem fibonacci_index : IsSubcategoryIndex ((5 + Real.sqrt 5) / 2) := by
  let e : Label ≃ SimpleClass Fibonacci.Category := GradedVec.simpleClassEquiv ℂ
  let := Fintype.ofEquiv Label e
  let : Simple tauLine := GradedVec.simple_line ℂ Label.tau
  let d := fusionFPDim ℂ tauLine
  have pos : 0 < d := fusionFPDim_pos_of_nonzero ℂ tauLine (Simple.not_isZero _)
  have sq : d ^ 2 = 1 + d := by
    have h : fusionFPDim ℂ ((𝟙_ Fibonacci.Category) ⊞ tauLine) =
        fusionFPDim ℂ (𝟙_ Fibonacci.Category) + d :=
      fusionFPDim_bicone ℂ (BinaryBiproduct.bicone _ _) biprod.total
    rw [← fusionFPDim_iso ℂ tauTensorTau, fusionFPDim_tensor, fusionFPDim_unit] at h
    exact (pow_two d).trans h
  have sum : (Finset.univ : Finset Label) = {.vacuum, .tau} := by decide
  have v : fusionFPDim ℂ (e .vacuum).rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  have t : fusionFPDim ℂ (e .tau).rep = d := fusionFPDim_iso ℂ (SimpleClass.repOfIso tauLine)
  have eq : fusionGlobalFPDim (C := Fibonacci.Category) ℂ = (5 + Real.sqrt 5) / 2 := by
    rw [fusionGlobalFPDim_numbering ℂ e, sum, Finset.sum_pair (by decide), v, t]
    have s : (2*d-1)^2 = 5 := by nlinarith
    have r := Real.sqrt_sq (by nlinarith : 0 ≤ 2*d-1)
    rw [s] at r
    linarith
  exact eq ▸ index_of_global Fibonacci.Category

theorem evenE6_index : IsSubcategoryIndex (3 + Real.sqrt 3) := by
  let e := EvenE6.numbering
  let := Fintype.ofEquiv (Fin 3) e
  let S := ClosedSimpleClasses.invertibles ℂ EvenE6.Category
  let d : Fin 3 → ℝ := ![1, 1 + Real.sqrt 3, 1]
  have char : (RankThree.selfDualTable 1 0 2 0).DimensionCharacter d := by
    constructor
    · intro i
      fin_cases i <;> simp [d]
      positivity
    intro i j
    fin_cases i <;> fin_cases j <;> simp [RankThree.selfDualTable, Fin.sum_univ_three, d]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have dim (i : Fin 3) : fusionFPDim ℂ (e i).rep = d i := by
    rw [← categoryTable_fpDim ℂ e, show categoryTable ℂ e = _ from EvenE6.categoryTable_eq,
      char.fpDim_eq]
  have mem (i : Fin 3) : S.mem (e i) ↔ d i = 1 := by
    rw [← dim]
    exact ⟨fun h => fusionFPDim_rep_of_invertible ℂ _ h,
      fun h => tensorInvertible_of_fusionFPDim_sq ℂ _ (by rw [h, one_pow])⟩
  have two : S.fpDim = 2 := by
    rw [S.fpDim_eq_sum, Finset.sum_filter, ← Equiv.sum_comp e]
    have ne : (1 : ℝ) + Real.sqrt 3 ≠ 1 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    simp_rw [mem, dim]
    norm_num [Fin.sum_univ_three, d, ne]
  refine ⟨EvenE6.Category, inferInstance, inferInstance, inferInstance, S, ?_⟩
  rw [ClosedSimpleClasses.fpIndex, two, ← categoryTable_globalFPDim ℂ e,
    show categoryTable ℂ e = _ from EvenE6.categoryTable_eq, RankThree.evenE6_globalFPDim]
  ring

/-- Corollary 10.9, both directions of the FP classification. -/
theorem corollary10_9_fp_iff {x : ℝ} (small : x ≤ 5) :
    IsSubcategoryIndex x ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = (5 + Real.sqrt 5) / 2 ∨
      x = 4 ∨ x = 3 + Real.sqrt 3 ∨ x = 5 := by
  constructor
  · rintro ⟨C, cat, fus, fin, E, rfl⟩
    exact corollary10_9_fp E small
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simpa using cyclic_index 1
  · simpa using cyclic_index 2
  · simpa using cyclic_index 3
  · exact fibonacci_index
  · simpa using cyclic_index 4
  · exact evenE6_index
  · simpa using cyclic_index 5

end CatLib.Frobenius.Local
