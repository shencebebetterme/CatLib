/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:07:57 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Phases
public import CatLib.Classification.RankFour.IzumiXu.Double.Rows
public import CatLib.FusionCategory.NearGroup.FourExceptional

/-! # The linear pentagon equations for the two-copy core -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Ninth Row
abbrev LRow := Row ℕ

def sumG {α : Type} (f : Group → Row α) : Row α := f 0 ++ f 1 ++ f 2

def sumM {α : Type} (f : Slot → Row α) : Row α := sumG fun a => f (a,0) ++ f (a,1)

theorem dot_sumG {α : Type} (z η : ℂ) (x : α → ℂ) (f : Group → Row α) :
    dot z η x (sumG f) = ∑ a, dot z η x (f a) := by
  simp only [sumG,dot_append,Fin.sum_univ_three]

theorem dot_sumM {α : Type} (z η : ℂ) (x : α → ℂ) (f : Slot → Row α) :
    dot z η x (sumM f) = ∑ i, dot z η x (f i) := by
  simp only [sumM,dot_sumG,dot_append,Fintype.sum_prod_type,Fin.sum_univ_two]

def triple (a b d : Coeff) : Coeff :=
  if a = 0 ∨ b = 0 ∨ d = 0 then 0 else (a ⊛ b) ⊛ d

theorem value_triple {z η : ℂ} (p : Roots z η) (a b d : Coeff) :
    value z η (triple a b d) = value z η a * value z η b * value z η d := by
  unfold triple
  split
  · next e => rcases e with rfl|(rfl|rfl) <;> simp
  rw [value_times p,value_times p]

/-- Linear equations with a vacuum or an exceptional output. -/
inductive Linear where
  | cap (i j : Slot)
  | capTurn (i j r l : Slot)
  | cupTurn (i l m n : Slot)

namespace Choice
variable (c : Choice)

/-- Pentagons after clearing the factors of three in the rotation and
cup, and dividing the core by the vacuum. -/
def line : Linear → LRow
  | .cap i j =>
    (sumM fun w => sumM fun q => sumM fun v =>
      term (address i j w q) (triple (c.Z i j w q) (c.J q v) (c.W 0 w v))) ++
    sumG fun a => term 0 (const 3 ⊛ c.W a i j)
  | .capTurn i j r l =>
    (sumM fun w => sumM fun q =>
      term (address i j w q) (triple (c.Z i j w q) (c.W 0 q r) (c.J w l))) ++
    sumM fun g => term (address j r l g) (triple (const (-3)) (c.Z j r l g) (c.W 0 i g))
  | .cupTurn i l m n =>
    (sumM fun w => sumM fun v =>
      term (address w v l m) (triple (c.J i w) (c.V 0 v n) (c.Z w v l m))) ++
    sumM fun g => term (address i g m n) (triple (const (-3)) (c.V 0 l g) (c.Z i g m n))

end Choice

theorem sum_coord (f : Slots .six → ℂ) : (∑ i, f i) = ∑ k, f (coord k) :=
  (Equiv.sum_comp coord f).symm

namespace Positioned
variable {R : Data} {c : Choice} {η : ℂ} (h : Positioned R c η)
include h

theorem cap_line (i j : Slot) :
    dot (zeta R) η (point R) (c.line (.cap i j)) = 0 := by
  have e := h.core_cap_linear h.vac (coord i) (coord j)
  simp only [sum_coord] at e
  let t := 3 * (vac R)⁻¹
  have d := congrArg (fun x => t * x) e
  rw [mul_zero,mul_add] at d
  refine Eq.trans ?_ d
  simp only [Choice.line,dot_append,dot_sumM,dot_sumG,dot_term,value_triple h.roots,
    value_times h.roots,value_const,h.J_value,h.W_value,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun v _ => ?_
    unfold t
    linear_combination
      3 * S.rotation R 0 (coord q) (coord v) * S.cap R 0 (coord w) (coord v) * h.Z_value i j w q
  · refine Finset.sum_congr rfl fun a _ => ?_
    have v : vac R ≠ 0 := h.vac
    have u : point R 0 = 1 := rfl
    rw [u]
    change _ = 3 * (vac R)⁻¹ * (_ * vac R)
    norm_num
    field_simp

theorem cap_turn_line (i j r l : Slot) :
    dot (zeta R) η (point R) (c.line (.capTurn i j r l)) = 0 := by
  have e := S.core_cap_turn R (coord i) (coord j) (coord r) (coord l)
  simp only [sum_coord] at e
  have d := congrArg (fun x => 3 * (vac R)⁻¹ * x) e
  rw [← sub_eq_zero,sub_eq_add_neg,← neg_mul] at d
  refine Eq.trans ?_ d
  simp only [Choice.line,dot_append,dot_sumM,dot_term,value_triple h.roots,
    value_const,h.J_value,h.W_value,Finset.mul_sum,Int.cast_neg,Int.cast_ofNat]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q _ => ?_
    linear_combination
      3 * S.cap R 0 (coord q) (coord r) * S.rotation R 0 (coord w) (coord l) * h.Z_value i j w q
  · refine Finset.sum_congr rfl fun g _ => ?_
    linear_combination -3 * S.cap R 0 (coord i) (coord g) * h.Z_value j r l g

theorem cup_turn_line (i l m n : Slot) :
    dot (zeta R) η (point R) (c.line (.cupTurn i l m n)) = 0 := by
  have e := S.core_cup_turn R (coord i) (coord l) (coord m) (coord n)
  simp only [sum_coord] at e
  have d := congrArg (fun x => 9 * (vac R)⁻¹ ^ 2 * x) e
  rw [← sub_eq_zero,sub_eq_add_neg,← neg_mul] at d
  refine Eq.trans ?_ d
  simp only [Choice.line,dot_append,dot_sumM,dot_term,value_triple h.roots,
    value_const,h.J_value,h.V_value,Finset.mul_sum,Int.cast_neg,Int.cast_ofNat]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    linear_combination
      9 * (vac R)⁻¹ * S.rotation R 0 (coord i) (coord w) * S.cup R 0 (coord v) (coord n) *
        h.Z_value w v l m
  · refine Finset.sum_congr rfl fun g _ => ?_
    linear_combination -9 * (vac R)⁻¹ * S.cup R 0 (coord l) (coord g) * h.Z_value i g m n

theorem line_eq : ∀ l, dot (zeta R) η (point R) (c.line l) = 0
  | .cap i j => h.cap_line i j
  | .capTurn i j r l => h.cap_turn_line i j r l
  | .cupTurn i l m n => h.cup_turn_line i l m n

end Positioned

end CatLib.IzumiXu.Classification.Double
