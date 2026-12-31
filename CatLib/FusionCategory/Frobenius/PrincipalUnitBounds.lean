/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:50:11 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.AdicPowers

/-! # Power estimates on a small group of principal units

Dividing the change under an ℓ-power by that power gives a Cauchy
sequence with a quadratic error bound. This works inside a finite
coefficient extension even though the algebraic closure is incomplete.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open IsUltrametricDist
variable {ℓ : ℕ} [pr : Fact ℓ.Prime]
local notation "K" => PadicAlgCl ℓ
local notation "d" => ‖(ℓ : K)‖

theorem ell_pos : 0 < d :=
  norm_pos_iff.mpr (by exact_mod_cast pr.out.ne_zero)

theorem ell_lt : d < 1 := by
  have e := PadicAlgCl.norm_extends ℓ (ℓ : ℚ_[ℓ])
  rw [map_natCast] at e
  exact e.trans_lt Padic.norm_p_lt_one

theorem sub_le (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_le_max x (-y)

theorem equinorm {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← norm_neg y]
  exact norm_eq_of_add_norm_lt_max (lt_max_of_lt_right (by rwa [norm_neg,← sub_eq_add_neg]))

def Principal (x : K) : Prop := ‖x-1‖ < d

variable {x y : PadicAlgCl ℓ}

theorem Principal.unit (h : Principal x) : ‖x‖ = 1 :=
  (equinorm (h.trans (ell_lt.trans_eq (norm_one.symm)))).trans norm_one

theorem Principal.ne (h : Principal x) : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)

theorem principal_one : Principal (1 : K) := by
  simpa [Principal] using (ell_pos (ℓ := ℓ))

theorem Principal.mul (h : Principal x) (k : Principal y) : Principal (x*y) := by
  unfold Principal
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_mul,h.unit,one_mul]
  exact max_lt k h

theorem Principal.inv (h : Principal x) : Principal x⁻¹ := by
  unfold Principal
  rw [show x⁻¹-1 = (1-x)*x⁻¹ by field_simp [h.ne],norm_mul,norm_inv,h.unit,
    inv_one,mul_one,norm_sub_rev]
  exact h

theorem Principal.div (h : Principal x) (k : Principal y) : Principal (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem Principal.pow (h : Principal x) (n : ℕ) : Principal (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact principal_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Principal.remainder (h : Principal x) (n : ℕ) :
    ‖x^n-1-(n:K)*(x-1)‖ ≤ ‖x-1‖^2 ∧ ‖x^n-1‖ ≤ ‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ,Nat.cast_succ,
        show x^n*x-1-((n:K)+1)*(x-1) =
          x^n-1-(n:K)*(x-1) + (x^n-1)*(x-1) by ring]
      apply (norm_add_le_max _ _).trans
      apply max_le ih.1
      rw [norm_mul,sq]
      exact mul_le_mul_of_nonneg_right ih.2 (norm_nonneg _)
    rw [pow_succ,show x^n*x-1 = (x^n-1)*x+(x-1) by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul,h.unit,mul_one]
    exact max_le ih.2 le_rfl

theorem Principal.step (h : Principal x) : ‖x^ℓ-1‖ ≤ d * ‖x-1‖ := by
  let b := (ℓ:K)*(x-1)
  rw [show x^ℓ-1 = (x^ℓ-1-b) + b from (sub_add_cancel _ _).symm]
  apply (norm_add_le_max _ _).trans
  refine max_le ((h.remainder _).1.trans ?_) ((norm_mul _ _).le)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) (norm_nonneg _)

theorem Principal.bound (h : Principal x) (n : ℕ) : ‖x^(ℓ^n)-1‖ ≤ d^n * ‖x-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ ℓ,pow_mul,pow_succ',mul_assoc]
    exact (h.pow _).step.trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

end CatLib.Frobenius.Growth.Torus
