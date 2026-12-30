/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:08:31 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.LinearRows

/-! # Quadratic relations for the two-copy core -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Ninth Row
abbrev QRow := Row (ℕ × ℕ)

def product (x : ℕ → ℂ) (ij : ℕ × ℕ) := x ij.1 * x ij.2
abbrev Quad := Slot × Slot × Slot × Slot

/-- The quadratic pentagon with two vacuum channels. We have cleared
denominators and replaced the squared inverse vacuum by the affine
expression given by the dimension equation. -/
def Choice.quad (c : Choice) (u : Quad) : QRow :=
  let (i,j,l,m) := u
  (sumM fun w => sumM fun q => sumM fun v =>
    term (address i j w q,address w v l m)
      (const 3 ⊛ triple (c.Z i j w q) (c.J q v) (c.Z w v l m))) ++
  (sumG fun a => term (0,1) (triple (const 3) (c.W a i j) (c.V a l m))) ++
  term (0,0) (triple (const (-3)) (c.J j l) (c.J i m)) ++
  term (0,1) (triple (const (-6*c.parity)) (c.J j l) (c.J i m))

namespace Positioned
variable {R : Data} {c : Choice} {η : ℂ} (h : Positioned R c η)
include h

theorem inverse_square :
    (vac R)⁻¹ ^ 2 = 3 + 6 * c.sign * (vac R)⁻¹ := by
  have e : (3:ℂ) * vac R ^ 2 + c.sign * 6 * vac R = 1 := by
    simpa only [Slots,Group,Fintype.card_fin,Branch.mult,Nat.cast_ofNat] using h.mass
  have v : vac R ≠ 0 := h.vac
  field_simp
  linear_combination -e

theorem quad_eq (u : Quad) :
    dot (zeta R) η (product (point R)) (c.quad u) = 0 := by
  rcases u with ⟨i,j,l,m⟩
  have e := h.core_quadratic h.vac (coord i) (coord j) (coord l) (coord m)
  simp only [sum_coord] at e
  have d := congrArg (fun x => 9 * (vac R)⁻¹ ^ 2 * x) e
  rw [← sub_eq_zero,sub_eq_add_neg,mul_add] at d
  refine Eq.trans ?_ d
  have p : point R 0 = 1 := rfl
  have r : point R 1 = (vac R)⁻¹ := rfl
  simp only [Choice.quad,dot_append,dot_sumM,dot_sumG,dot_term,product,p,r,
    value_times h.roots,value_triple h.roots,value_const,h.J_value,h.W_value,h.V_value,
    Finset.mul_sum,Int.cast_neg,Int.cast_ofNat,Int.cast_mul,c.parity_cast]
  rw [add_assoc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun v _ => ?_
      linear_combination
        9 * S.rotation R 0 (coord q) (coord v) * value (zeta R) η (c.Z w v l m) *
          point R (address w v l m) * h.Z_value i j w q +
        9 * S.rotation R 0 (coord q) (coord v) * (vac R)⁻¹ *
          S.core R (coord i) (coord j) (coord w) (coord q) * h.Z_value w v l m
    · refine Finset.sum_congr rfl fun a _ => ?_
      ring
  · rw [h.inverse_square]
    ring

end Positioned

end CatLib.IzumiXu.Classification.Double
