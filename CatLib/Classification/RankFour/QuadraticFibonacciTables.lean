/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Models.RankFour.Membership
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.Classification.RankFour.NormalForm
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic

/-! # The Fibonacci product from its four simple dimensions

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/
@[expose] public section
namespace CatLib.RankFour.QuadraticConductor
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open scoped goldenRatio

/-- Constant coordinate of the simple dimensions in the basis 1,φ. -/
def fibonacciConstant : Fin 4 → ℕ := ![1,0,0,1]
/-- Golden-ratio coordinate of the simple dimensions in the basis 1,φ. -/
def fibonacciPhi : Fin 4 → ℕ := ![0,1,1,1]

/-- The simple Perron dimensions of the Fibonacci product in the model order. -/
noncomputable def fibonacciDimensions (i : Fin 4) : ℝ := (fibonacciConstant i:ℝ)+fibonacciPhi i*φ

private theorem golden_coefficients {a b c d : ℕ}
    (eq : (a:ℝ)+b*φ=(c:ℝ)+d*φ) : a=c ∧ b=d := by
  by_cases h : b=d
  · subst d;exact ⟨by exact_mod_cast add_right_cancel eq,rfl⟩
  · have ne : (b:ℝ)-d≠0 := sub_ne_zero.mpr (by exact_mod_cast h)
    exfalso
    apply Real.goldenRatio_irrational
    refine ⟨((c:ℚ)-a)/(b-d),?_⟩
    push_cast;apply (div_eq_iff ne).mpr;linarith only [eq]

/-- Comparing the constant and golden-ratio coordinates in each product
of two simples determines the whole symmetric fusion table. -/
theorem table_of_fibonacci_dimensions (t : FusionTable 4) (normal : t=selfDualPresentation t)
    (mult : ∀ i j,fibonacciDimensions i*fibonacciDimensions j=∑ k,(t i j k:ℝ)*fibonacciDimensions k) :
    t=Model.fibonacciSquared.table := by
  have eq (i j : Fin 4) :
      fibonacciConstant i*fibonacciConstant j+fibonacciPhi i*fibonacciPhi j=∑ k,t i j k*fibonacciConstant k ∧
      fibonacciConstant i*fibonacciPhi j+fibonacciPhi i*fibonacciConstant j+fibonacciPhi i*fibonacciPhi j=∑ k,t i j k*fibonacciPhi k := by
    apply golden_coefficients
    push_cast
    have h := mult i j
    simp only [fibonacciDimensions,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul] at h
    linear_combination h - (fibonacciPhi i:ℝ)*fibonacciPhi j*Real.goldenRatio_sq
  have aa := eq 1 1
  have ab := eq 1 2
  have az := eq 1 3
  have bb := eq 2 2
  have bz := eq 2 3
  have zz := eq 3 3
  rw [normal] at aa ab az bb bz zz ⊢
  simp [selfDualPresentation,selfDualTable,Fin.sum_univ_four,fibonacciConstant,fibonacciPhi,Matrix.cons_val] at aa ab az bb bz zz
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Model.table,selfDualPresentation,selfDualTable,Matrix.cons_val] <;> omega

/-- A unit-preserving numbering with Perron dimensions 1,φ,φ,1+φ
identifies the based ring and gives multiplicity-one spherical descent. -/
theorem fibonacci_product_of_simple_dimensions {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (dims : ∀ i,fusionFPDim ℂ (e i).rep=fibonacciDimensions i) :
    Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  have normal := category_selfDual_normal_form ℂ e hu (fun i => by
    let := simple_rightDual ℂ (e i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e i)))).symm)
  have table := table_of_fibonacci_dimensions (categoryTable ℂ e) normal (fun i j => by
    have h := (fusionFPDim_simple_character (C:=C)).2 (e i) (e j)
    rw [←e.sum_comp] at h
    simpa only [dims,categoryTable] using h)
  exact ⟨(Model.fibonacciSquared.represents_iff e).mpr (table ▸ ⟨Equiv.refl _,fun _ _ _ => rfl⟩),
    Model.spherical_of_selfDualMultiplicityOne .fibonacciSquared (by decide) e
      (by rw [table];exact ⟨Equiv.refl _,fun _ _ _ => rfl⟩)⟩

end CatLib.RankFour.QuadraticConductor
