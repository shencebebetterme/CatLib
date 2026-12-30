/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:23:30 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Dimension
public import CatLib.FusionCategory.Grothendieck.FullSquare
public import CatLib.FusionCategory.Grothendieck.TablePivotal
public import CatLib.Models.RankFour.Dimensions
import Mathlib.Tactic.LinearCombination

/-! # The spherical dimension parameter for 2D2

The invertible object fixes neither large simple. Its pivotal dimension
cannot be negative, since this would make the two large dimensions cancel
in the square row and give the excluded global dimension four.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory MonoidalCategory FusionTable FusionCenter TensorCategory
open ModelDimension Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

local notation "L" => Model.evenPart2D2.table_laws
local notation "T" => Model.evenPart2D2.table

variable (P : Realization ℂ L)

theorem unique_pivot : Subsingleton (PivotalStructure P.C) :=
  categoryTable_unique_pivot_of_products ℂ P.labels P.table_eq (by decide +kernel)

theorem spherical : ∃! p : PivotalStructure P.C, p.IsSpherical := by
  obtain ⟨p,t⟩ := spherical_of_rank_four ((Nat.card_congr P.labels.symm).trans (Nat.card_fin 4))
  exact ⟨p,t,fun _ _ => (unique_pivot P).elim _ _⟩

/-- The common dimension of the two large simples. -/
def parameter : ℂ := (globalDim ℂ P.C - 4) / 8

theorem global_dimension : globalDim ℂ P.C = 4 + 8 * parameter P := by
  unfold parameter
  ring

theorem parameter_sq : parameter P ^ 2 = 1 + 4 * parameter P := by
  have t := Model.dimension_root (by decide : Model.evenPart2D2 ≠ .fibonacciSquared) P
  rw [global_dimension] at t
  simp only [principal,quadratic,map_add,map_pow,map_mul,map_neg,aeval_X,aeval_C] at t
  norm_num at t
  linear_combination t / 64

private theorem values {a x y d : ℂ} (ha : a * a = 1) (hx : a * y = x)
    (hs : y * y = 1 + 2 * x + 2 * y) (eq : 4 + 8 * d = 2 + 2 * y ^ 2)
    (hn : 4 + 8 * d ≠ 4) : a = 1 ∧ x = d ∧ y = d := by
  have u : a = 1 := by
    rcases sq_eq_one_iff.mp ((pow_two a).trans ha) with h|h
    · exact h
    · rw [h,neg_one_mul] at hx
      apply False.elim
      apply hn
      linear_combination eq + 2 * hs - 4 * hx
  rw [u,one_mul] at hx
  subst x
  have t : y = d := by linear_combination -(eq + 2 * hs) / 8
  exact ⟨u,t,t⟩

/-- Every pivot has the same four dimensions. -/
theorem pivotal_labels (p : PivotalStructure P.C) (i : Fin 4) :
    pivotalDimension ℂ p (P.labels i).rep = ![1,1,parameter P,parameter P] i := by
  have unit : pivotalDimension ℂ p (P.labels 0).rep = 1 := by
    rw [((L).simple_labels ℂ P.labels P.table_eq).1]
    exact pivotalDimension_unit_class ℂ p
  have a := categoryTable_pivotal ℂ p P.labels 1 1
  have x := categoryTable_pivotal ℂ p P.labels 1 3
  have s := categoryTable_pivotal ℂ p P.labels 3 3
  norm_num [P.table_eq,Fin.sum_univ_four,Model.table,selfDualTable,Matrix.cons_val,unit] at a x s
  obtain ⟨e,f,g⟩ := values a x s ((global_dimension P).symm.trans (global_formula P.table_eq p))
    (by rw [← global_dimension]; exact global_ne_four P.table_eq)
  fin_cases i
  · exact unit
  · exact e
  · exact f
  · exact g

theorem pseudoUnitary_iff :
    IsPseudoUnitary P.C ↔ parameter P = 2 + (Real.sqrt 5 : ℂ) := by
  rw [P.pseudoUnitary_iff,Model.twoDTwo_globalFPDim,global_dimension]
  push_cast
  constructor
  · intro h
    linear_combination h / 8
  · intro h
    rw [h]
    ring

end CatLib.RankFour.TwoDTwo
