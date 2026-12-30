/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:04:12 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.DiagonalEntries

/-! # Vacuum duality in the two-dimensional character space -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Positioned
open Ninth
variable {R : Data} {c : Choice} {η : ℂ} (h : Positioned R c η)
include h

theorem roots : Roots (zeta R) η := ⟨h.cubic,h.root⟩

theorem cap_entry (d e : Copy) :
    cap R d e = if c.mate d = e then (c.weight d : ℂ) else 0 := by
  rw [h.pairing,c.form_apply h.valid]

theorem cup_entry (d e : Copy) :
    3 * (vac R)⁻¹ * cup R d e =
      if c.mate d = e then value (zeta R) η (c.dual d) else 0 := by
  let k := c.mate d
  have t : c.mate k = d := c.mate_involutive d
  have mass : cap R * cup R * rot R = (vac R / 3) • (1:Mat) := by
    simpa only [Group,Fintype.card_fin,Nat.cast_ofNat] using h.reduced_product h.vac
  have m := congrFun (congrFun mass k) e
  rw [h.turn,Choice.rotation,mul_diagonal,Matrix.mul_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul] at m
  simp only [h.cap_entry,t,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_eq_left] at m
  change (c.weight k : ℂ) * cup R d e * (c.sign * base (zeta R) * c.spin (zeta R) η e) =
    vac R / 3 * (if k = e then 1 else 0) at m
  by_cases p : k = e
  · subst e
    rw [ite_eq_left rfl,mul_one] at m
    rw [ite_eq_left (show c.mate d = k from rfl)]
    have v : vac R ≠ 0 := h.vac
    have q := c.dual_product h.roots d
    change value (zeta R) η (c.dual d) *
      ((c.weight k : ℂ) * (c.sign * base (zeta R) * c.spin (zeta R) η k)) = 1 at q
    field_simp
    linear_combination 3 * value (zeta R) η (c.dual d) * m - 3 * cup R d k * q
  · rw [ite_eq_right p,mul_zero] at m
    have t₁ := c.dual_product h.roots (c.mate e)
    rw [c.mate_involutive] at t₁
    have t₂ := c.weight_square k
    have n := right_ne_zero_of_mul (right_ne_zero_of_mul (ne_zero_of_eq_one t₁))
    have z : (c.weight k : ℂ) ≠ 0 := fun z => by rw [z] at t₂; norm_num at t₂
    rw [ite_eq_right p,(mul_eq_zero.mp ((mul_eq_zero.mp m).resolve_right n)).resolve_left z,
      mul_zero]

end Positioned

end CatLib.IzumiXu.Classification.Double
