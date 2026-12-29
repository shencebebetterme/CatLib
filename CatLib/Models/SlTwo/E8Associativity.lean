/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:49:44 +08:00
-/
module

public import CatLib.Models.SlTwo.E8Profiles
public import CatLib.Models.SlTwo.E8Multiplication
public import CatLib.FusionCategory.FusionChannels.SupportedProduct
import all Mathlib.Data.List.Sort
import Mathlib.Tactic.LinearCombination

/-! # Associativity of the level twenty-eight extension

Compute only on the four supported intermediate weights. A signed
permutation preserves the squared norm on the two sides. Orthogonality
therefore forces all remaining components to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E8
open Summand Racah
set_option maxHeartbeats 7000000
set_option maxRecDepth 4000

private def degree : Summand → ℕ
  | o | j => 0
  | a | b => 1

private theorem degree_eq (i : Summand) : qdim 28 (weight i) = dim ^ degree i := by
  cases i <;> simp [degree, weight, dim_ten, dim_eighteen, dim_top]

private def entry (i l t d x y : Summand) : ℂ :=
  table (degree x + degree y)
    (profile (weight i) (weight l) (weight t) (weight d) (weight x) (weight y))

private theorem replace_entry (i l t d x y : Summand)
    (h : coeff i l x * coeff x t d ≠ 0) :
    racahF 28 (weight i) (weight l) (weight t) (weight d) (weight x) (weight y) *
        (coeff l t y * coeff i y d) =
      entry i l t d x y * (coeff l t y * coeff i y d) := by
  by_cases z : coeff l t y * coeff i y d = 0
  · rw [z, mul_zero, mul_zero]
  rw [profile_entry _ _ _ _ _ _ _ (allowed _ _ _ (left_ne_zero_of_mul h))
    (allowed _ _ _ (right_ne_zero_of_mul h)) (allowed _ _ _ (left_ne_zero_of_mul z))
    (allowed _ _ _ (right_ne_zero_of_mul z)), degree_eq, degree_eq, ← pow_add]
  rfl

private def Row (i l t d x : Summand) : Prop :=
  coeff i l x * coeff x t d =
    entry i l t d x o * (coeff l t o * coeff i o d) +
    (entry i l t d x a * (coeff l t a * coeff i a d) +
    (entry i l t d x b * (coeff l t b * coeff i b d) +
     entry i l t d x j * (coeff l t j * coeff i j d)))

local macro "reduce_entry" : tactic => `(tactic|
  first
  | erw [scale_interior mixed_base]
  | erw [scale_interior mixed_opposite]
  | erw [scale_unit unit_base]
  | erw [scale_unit (reflected unit_base)]
  | erw [scale_zero corner_base]
  | erw [scale_zero cap_base]
  | erw [scale_zero (reflected corner_base)]
  | erw [scale_zero (reflected cap_base)]
  | erw [scale_one 0 upper_base]
  | erw [scale_one 0 lower_base]
  | erw [scale_one 0 (reflected lower_base)]
  | erw [scale_one 0 (reflected upper_base)]
  | erw [scale_two 0 cap_base]
  | erw [scale_two 0 upper_base]
  | erw [scale_two 0 lower_base]
  | erw [scale_two 0 (reflected lower_base)]
  | erw [scale_two 0 (reflected upper_base)]
  | erw [scale_two 0 (reflected cap_base)]
  | erw [scale_one 1 upper_base]
  | erw [scale_one 1 lower_base]
  | erw [scale_one 1 (reflected lower_base)]
  | erw [scale_one 1 (reflected upper_base)]
  | erw [scale_interior eighteen_base]
  | erw [scale_interior ten_base]
  | erw [scale_interior ten_opposite]
  | erw [scale_two 1 upper_base]
  | erw [scale_two 1 lower_base]
  | erw [scale_two 1 (reflected lower_base)]
  | erw [scale_two 1 (reflected upper_base)]
  | erw [scale_interior eighteen_opposite]
)

local macro "solve_row" : tactic => `(tactic| (
  simp only [Row, coeff, mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul, entry,
    degree, Nat.reduceAdd]
  repeat reduce_entry
  all_goals try simp only [zpow_zero,zpow_one,one_mul,neg_mul,neg_neg,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_div,show ((2:ℝ):ℂ) = 2 by norm_num]
  all_goals first
  | ring1
  | linear_combination vacuum_eq
  | linear_combination -vacuum_eq
  | linear_combination ten_eq
  | linear_combination -ten_eq
  | linear_combination eighteen_eq
  | linear_combination -eighteen_eq))

local macro "rows" h:ident l:ident x:ident t:ident d:ident : tactic => `(tactic| (
  cases ($l) <;> cases ($x) <;> try exact ((left_ne_zero_of_mul $h) rfl).elim
  all_goals cases ($t) <;> cases ($d) <;> first | exact ((right_ne_zero_of_mul $h) rfl).elim | solve_row))

private theorem rows_o (l t d x : Summand) (h : coeff o l x * coeff x t d ≠ 0) :
    Row o l t d x := by
  rows h l x t d

private theorem rows_a (l t d x : Summand) (h : coeff a l x * coeff x t d ≠ 0) :
    Row a l t d x := by
  rows h l x t d

private theorem rows_b (l t d x : Summand) (h : coeff b l x * coeff x t d ≠ 0) :
    Row b l t d x := by
  rows h l x t d

private theorem rows_j (l t d x : Summand) (h : coeff j l x * coeff x t d ≠ 0) :
    Row j l t d x := by
  rows h l x t d

private theorem rows_eq (i l t d x : Summand) (h : coeff i l x * coeff x t d ≠ 0) :
    Row i l t d x := by
  cases i
  · exact rows_o l t d x h
  · exact rows_a l t d x h
  · exact rows_b l t d x h
  · exact rows_j l t d x h

private theorem equal_norms (i l t d : Summand) :
    (∑ x ∈ productData.supp, Complex.normSq
      (productData.m (weight i) (weight l) x * productData.m x (weight t) (weight d))) =
    (∑ y ∈ productData.supp, Complex.normSq
      (productData.m (weight l) (weight t) y * productData.m (weight i) y (weight d))) := by
  simp only [sum_support, on_weight]
  cases i <;> cases l <;> cases t <;> cases d <;>
    simp only [coeff, map_mul, Complex.normSq_neg, map_zero, map_one, zero_mul, mul_zero,
      zero_add, add_zero, one_mul, mul_one] <;> ring

theorem associative : productData.Associative (data 28).recoupling := by
  apply productData.associative_of_support (data 28).recoupling (racahF_real 28)
  · intro i hi l hl t ht d hd
    obtain ⟨i,rfl⟩ := label hi
    obtain ⟨l,rfl⟩ := label hl
    obtain ⟨t,rfl⟩ := label ht
    obtain ⟨d,rfl⟩ := label hd
    exact equal_norms i l t d
  intro i hi l hl t ht d hd x hx nz
  obtain ⟨i,rfl⟩ := label hi
  obtain ⟨l,rfl⟩ := label hl
  obtain ⟨t,rfl⟩ := label ht
  obtain ⟨d,rfl⟩ := label hd
  obtain ⟨x,rfl⟩ := label hx
  simp only [on_weight] at nz
  have r : (data 28).recoupling.F = racahF 28 := rfl
  simp only [sum_support, on_weight, r, replace_entry i l t d x _ nz]
  exact rows_eq i l t d x nz

end CatLib.SlTwo.SU2.E8
