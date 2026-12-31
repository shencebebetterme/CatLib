/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:15:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformizerPowers
public import CatLib.FusionCategory.Frobenius.TruncatedVariable

/-! # A local Taylor bound for arbitrary characteristic powers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
open External.Companion.Evaluation
variable {E : Type} [Field E] {q : ℕ} {x : E} {o : OrderAt E}
variable {p n : ℕ} [Fact p.Prime] [CharP E p]
local notation "φ₀" => iterateFrobenius E p n

theorem reduce_power (P : E[X]) (x : E) (p n : ℕ) [Fact p.Prime] [CharP E p] :
    ∃ Q : E[X], Q.natDegree < p^n ∧
      (Q.map (iterateFrobenius E p n)).eval x = (P.map (iterateFrobenius E p n)).eval x ∧
      cut (p^n) (taylor x (Q.map (iterateFrobenius E p n))) =
        cut (p^n) (taylor x (P.map (iterateFrobenius E p n))) := by
  let d := X^(p^n) - C x
  have ne : p^n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have nd : d ≠ 1 := fun h => ne (by
    rw [← natDegree_X_pow_sub_C (r := x) (n := p^n),show X^(p^n) - C x = 1 from h,natDegree_one])
  have mon : d.Monic := monic_X_pow_sub_C _ ne
  refine ⟨P %ₘ d,?_,?_,?_⟩
  · exact (natDegree_modByMonic_lt P mon nd).trans_eq natDegree_X_pow_sub_C
  · rw [modByMonic_eq_sub_mul_div,Polynomial.map_sub,Polynomial.map_mul,
      eval_sub,eval_mul]
    simp [d,iterateFrobenius_def]
  rw [modByMonic_eq_sub_mul_div,Polynomial.map_sub,Polynomial.map_mul,
    map_sub,taylor_mul,map_sub,map_mul]
  have h : taylor x (d.map (iterateFrobenius E p n)) = X^(p^n) := by
    unfold d
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_sub,taylor_C,taylor_X_pow,
      add_pow_char_pow,← map_pow,iterateFrobenius_def,add_sub_cancel_right]
  rw [h,cut,AdjoinRoot.mk_eq_zero.mpr (dvd_refl _),zero_mul,sub_zero]

theorem scaled_taylor (hx : x ≠ 0) (v : o.v x = 1) (P : E[X]) {b s : E} (ne : b ≠ 0)
    (ok : o.AtLeast 0 s) (e : (P.map φ₀).eval x = b^(p^n) * s)
    {j : ℕ} (lt : j < p^n) :
    ∃ z : E, o.AtLeast 0 z ∧ (taylor x (P.map φ₀)).coeff j = b^(p^n) * z := by
  obtain ⟨Q,d,ev,u⟩ := reduce_power (C b⁻¹ * P) x p n
  have eq : (C b⁻¹ * P).map φ₀ = C ((b^(p^n))⁻¹) * P.map φ₀ := by
    rw [Polynomial.map_mul,map_C,map_inv₀]
    rfl
  rw [eq,eval_mul,eval_C,e,inv_mul_cancel_left₀ (pow_ne_zero _ ne)] at ev
  have l : o.AtLeast 0 ((Q.map φ₀).eval x) := ev.symm ▸ ok
  refine ⟨_,taylor_integral hx v φ₀ (fun _ => rfl) Q d l j,?_⟩
  rw [cut_eq.mp u j lt,eq,taylor_mul,taylor_C,coeff_C_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ ne)]

end CatLib.Frobenius.External.Companion.Affine.Jets
