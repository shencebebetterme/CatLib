/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:51:45 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PrincipalSlope

/-! # A logarithmic coordinate preserving distances on principal units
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

variable {x y : PadicAlgCl ℓ}

theorem Principal.powers (h : Principal x) :
    Tendsto (fun n : ℕ => x ^ (ℓ^n)) atTop (𝓝 1) := by
  have t := (h.limit.mul (ell_zero (ℓ := ℓ))).add_const (1 : K)
  simp only [mul_zero,zero_add] at t
  refine t.congr (fun n => ?_)
  rw [approximation,div_mul_cancel₀ _ (pow_ne_zero _ ell_ne),sub_add_cancel]

theorem Principal.size (h : Principal x) : ‖logarithm x‖ = ‖x-1‖ := by
  rcases (norm_nonneg (x-1)).eq_or_lt with e|e
  · have q := h.quadratic
    rw [← e,zero_pow (by decide : 2 ≠ 0),zero_div] at q
    exact congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm q (norm_nonneg _))))
  apply equinorm
  refine h.quadratic.trans_lt ((div_lt_iff₀ ell_pos).mpr ?_)
  rw [sq]
  exact mul_lt_mul_of_pos_left h e

theorem Principal.additive (h : Principal x) (k : Principal y) :
    logarithm (x*y) = logarithm x + logarithm y := by
  have t := (h.limit.mul k.powers).add k.limit
  rw [mul_one] at t
  apply tendsto_nhds_unique (h.mul k).limit
  refine t.congr (fun n => ?_)
  simp only [approximation,mul_pow]
  ring

theorem Principal.subtractive (h : Principal x) (k : Principal y) :
    logarithm (x/y) = logarithm x - logarithm y := by
  rw [eq_sub_iff_add_eq,← (h.div k).additive k,div_mul_cancel₀ _ k.ne]

theorem Principal.dist (h : Principal x) (k : Principal y) :
    ‖logarithm x - logarithm y‖ = ‖x-y‖ := by
  rw [← h.subtractive k,(h.div k).size,div_sub_one k.ne,norm_div,k.unit,div_one]

theorem Principal.inj (h : Principal x) (k : Principal y) :
    logarithm x = logarithm y ↔ x = y := by
  rw [← sub_eq_zero,← norm_eq_zero,h.dist k,norm_eq_zero,sub_eq_zero]

theorem Principal.log_ne (h : Principal x) (e : x ≠ 1) : logarithm x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.size]; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))

theorem Principal.cont {A : Type*} [TopologicalSpace A] {f : A → PadicAlgCl ℓ}
    (hf : ∀ a, Principal (f a)) (c : Continuous f) : Continuous (fun a => logarithm (f a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm,(hf _).dist (hf a)] using
    (tendsto_iff_dist_tendsto_zero.mp (c.tendsto a))

end CatLib.Frobenius.Growth.Torus
