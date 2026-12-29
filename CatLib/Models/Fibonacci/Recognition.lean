/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:31:08 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.FusionCategory.Fibonacci.TensorForm
public import CatLib.Models.Fibonacci.Dimension
public import CatLib.Models.SlTwo.Fibonacci

/-! # Recognition of the spherical Fibonacci category and its Galois conjugate -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open ChannelComparison Label

def simpleLabels : Labels (Split.obj tauLine) where
  index := (show Bool ≃ Label from
    { toFun := fun i => if i then tau else vacuum
      invFun := fun j => match j with | vacuum => false | tau => true
      left_inv := by intro i; cases i <;> rfl
      right_inv := by intro j; cases j <;> rfl }).trans (GradedVec.simpleClassEquiv ℂ)
  iso i := by
    cases i
    · exact (SimpleClass.repOfIso (GradedVec.line ℂ vacuum)).symm
    · exact (SimpleClass.repOfIso (GradedVec.line ℂ tau)).symm

local instance tauLineSimple : Simple tauLine := GradedVec.simple_line ℂ tau

theorem tau_fp : fusionFPDim ℂ tauLine = φ := by
  have pos := fusionFPDim_pos_of_nonzero ℂ tauLine (Simple.not_isZero _)
  have factor : (fusionFPDim ℂ tauLine - φ) * (fusionFPDim ℂ tauLine * φ + 1) = 0 := by
    linear_combination φ * tau_square - fusionFPDim ℂ tauLine * Real.goldenRatio_sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right
    (add_pos (mul_pos pos Real.goldenRatio_pos) one_pos).ne')

/-- The intrinsic dimension of the pseudo-unitary form. -/
theorem standard_globalDim :
    TensorCategory.globalDim ℂ Category = (5 + (Real.sqrt 5 : ℂ)) / 2 := by
  obtain ⟨s,h⟩ := pseudoUnitary
  rw [FusionCategory.intrinsicDim_eq ℂ Category s,h,global_dimension,tau_fp,Real.goldenRatio]
  push_cast
  ring

abbrev pivot := ribbon.toBraidingTwist.toPivotal

variable {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory ℂ C]

/-- The usual Fibonacci category or the conjugate in which √5 changes sign,
with the standard spherical structures in both cases. -/
def IsForm (p : PivotalStructure C) : Prop :=
  PivotallyEquivalent ℂ p pivot ∨
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ) ∧ Split.ConjugatePivot p pivot σ

theorem unique_pivot {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {n : ℕ} (e : Fin n ≃ SimpleClass C)
    (sq : ∀ i, categoryTable ℂ e i i i ≠ 0) : Subsingleton (PivotalStructure C) := by
  apply subsingleton_pivotal_of_squares ℂ
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  have h : 0 < Module.finrank ℂ ((e j).rep ⟶ (e j).rep ⊗ (e j).rep) :=
    Nat.pos_of_ne_zero (sq j)
  let := Module.finrank_pos_iff.mp h
  exact exists_ne 0

/-- Both simple objects occur in their own tensor squares. -/
theorem unique_pivot_of_fibonacci {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (e : Fin 2 ≃ SimpleClass C) (u : e 0 = fusionUnitClass ℂ)
    (m : ∀ i, categoryTable ℂ e 1 1 i = 1) : Subsingleton (PivotalStructure C) :=
  unique_pivot e (by
    intro i
    fin_cases i
    · have h := (categoryTable_laws ℂ e).1 0 0
      rw [← u,Equiv.symm_apply_apply] at h
      simpa using h.trans_ne (by simp)
    · exact (m 1).trans_ne one_ne_zero)

/-- No braiding is required on the input category. -/
theorem recognition [Fintype (SimpleClass C)] (p : PivotalStructure C)
    (e : Fin 2 ≃ SimpleClass C) (u : e 0 = fusionUnitClass ℂ)
    (m : ∀ i, categoryTable ℂ e 1 1 i = 1) : IsForm p := by
  obtain ⟨⟨v⟩,d,⟨S⟩⟩ := Split.from_table e u m
  let := unique_pivot_of_fibonacci e u m
  exact Split.pivotal_forms p pivot v simpleLabels d tau_fp S (Split.ofIso tauTensorTau)

end CatLib.Fibonacci
