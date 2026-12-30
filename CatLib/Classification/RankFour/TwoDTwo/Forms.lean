/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:25:38 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Pivotal
public import CatLib.FusionCategory.Grothendieck.ComplexConjugate
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence
public import CatLib.Models.TwoDTwo.Unitary
import Mathlib.Tactic.LinearCombination

/-! # Both dimension parameters on actual 2D2 categories

The two roots are realized on one underlying tensor category with two
complex scalar structures. The positive choice uses the original unitary
model, so no change of category or simple labels is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory FusionTable TensorCategory ModelDimension Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

local notation "L" => Model.evenPart2D2.table_laws
local notation "S" => (Real.sqrt 5 : ℂ)
local notation "R" => CatLib.TwoDTwo.realization

private theorem sqrt_sq : S ^ 2 = 5 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem parameter_conjugate (P : Realization ℂ L) (σ : ℂ ≃+* ℂ) :
    parameter (P.conjugate σ) = σ (parameter P) := by
  unfold parameter
  have e : globalDim ℂ (P.conjugate σ).C = σ (globalDim ℂ P.C) :=
    conjugate_globalDim (C := P.C) σ
  rw [e,map_div₀,map_sub,map_ofNat,map_ofNat]

theorem parameter_model : parameter R = 2 + S :=
  (pseudoUnitary_iff R).mp CatLib.TwoDTwo.unitaryModel.pseudoUnitary

theorem parameter_cases (P : Realization ℂ L) :
    parameter P = 2 + S ∨ parameter P = 2 - S := by
  rw [← sub_eq_zero,← sub_eq_zero (a := parameter P) (b := 2 - S),← mul_eq_zero]
  linear_combination parameter_sq P - sqrt_sq

theorem exists_exchange : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ S = -S := by
  have h : aeval (4 + 8 * (2 - S)) (principal .evenPart2D2) = 0 := by
    simp only [principal,quadratic,map_add,map_pow,map_mul,map_neg,aeval_X,aeval_C]
    norm_num
    linear_combination 64 * sqrt_sq
  obtain ⟨σ,e⟩ := (Model.dimension_iff_conjugate
    (by decide : Model.evenPart2D2 ≠ .fibonacciSquared) R _).mp h
  rw [global_dimension,parameter_conjugate,parameter_model,map_add,map_ofNat] at e
  refine ⟨σ,?_⟩
  change 4 + 8 * (2 + σ S) = _ at e
  linear_combination e / 8

/-- The scalar twist taking the positive category to the second form.
Only its action on the dimension field is relevant. -/
def exchange : ℂ ≃ₐ[ℚ] ℂ := exists_exchange.choose

theorem exchange_sqrt : exchange S = -S := exists_exchange.choose_spec

def other : Realization.{1,0} ℂ L := (R).conjugate exchange.toRingEquiv

theorem parameter_other : parameter other = 2 - S := by
  rw [other,parameter_conjugate,parameter_model,map_add,map_ofNat]
  exact congrArg (2 + ·) exchange_sqrt

theorem other_not_pseudoUnitary : ¬ IsPseudoUnitary other.C := by
  rw [pseudoUnitary_iff,parameter_other]
  intro h
  have z : S = 0 := by linear_combination -h / 2
  have := sqrt_sq
  norm_num [z] at this

theorem dimension_eq_iff_parameter (P : Realization ℂ L) (Q : Realization ℂ L) :
    globalDim ℂ P.C = globalDim ℂ Q.C ↔ parameter P = parameter Q := by
  rw [global_dimension,global_dimension,add_right_inj]
  exact mul_right_inj' (by norm_num)

end CatLib.RankFour.TwoDTwo
