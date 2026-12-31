/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:14:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameExpansion
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Integral coefficients in powers of a uniformizer -/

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

def valuationRing (o : OrderAt E) : Subring E where
  carrier := {a | o.AtLeast 0 a}
  zero_mem' := o.zero _
  one_mem' := Or.inr o.one.ge
  add_mem' ha hb := OrderAt.AtLeast.add ha hb
  mul_mem' ha hb := (OrderAt.AtLeast.mul ha hb).mono (by simp)
  neg_mem' {a} h := by simpa only [Set.mem_ofPred_eq,OrderAt.AtLeast,neg_eq_zero,o.neg] using h

theorem power_order (hx : x ≠ 0) (v : o.v x = 1) (f : Fin q → E) (i : Fin q)
    (ne : f i ^ q * x ^ i.val ≠ 0) :
    o.v (f i ^ q * x ^ i.val) = q * o.v (f i) + i.val := by
  have h : 0 < q := Nat.zero_lt_of_lt i.isLt
  have m : f i ≠ 0 := fun e => ne (by rw [e,zero_pow h.ne',zero_mul])
  rw [o.mul _ _ (pow_ne_zero _ m) (pow_ne_zero _ hx),o.pow _ m,o.pow _ hx,v,mul_one]

theorem coefficients_regular (hx : x ≠ 0) (v : o.v x = 1) (f : Fin q → E)
    (ok : o.AtLeast 0 (∑ i : Fin q, f i ^ q * x ^ i.val)) :
    ∀ i, o.AtLeast 0 (f i) := by
  intro i
  have sep (i j : Fin q) (hi : f i ^ q * x ^ i.val ≠ 0) (hj : f j ^ q * x ^ j.val ≠ 0)
      (e : o.v (f i ^ q * x ^ i.val) = o.v (f j ^ q * x ^ j.val)) : i = j := by
    rw [power_order hx v f i hi,power_order hx v f j hj] at e
    have d : (q : ℤ) ∣ (i.val : ℤ) - j.val := by
      refine ⟨o.v (f j) - o.v (f i),?_⟩
      rw [mul_sub]
      omega
    have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    exact Fin.ext (by omega)
  by_cases ne : f i = 0
  · exact Or.inl ne
  have h := (o.term sep ok i).resolve_left (mul_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ hx))
  rw [power_order hx v f i (mul_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ hx))] at h
  right
  by_contra! bad
  have e := mul_le_mul_of_nonneg_left (show o.v (f i) ≤ -1 by omega) (Int.natCast_nonneg q)
  rw [mul_neg_one] at e
  omega

theorem taylor_integral (hx : x ≠ 0) (v : o.v x = 1) (φ : E →+* E)
    (pow : ∀ a, φ a = a ^ q) (P : E[X]) (lt : P.natDegree < q)
    (ok : o.AtLeast 0 ((P.map φ).eval x)) (j : ℕ) :
    o.AtLeast 0 ((taylor x (P.map φ)).coeff j) := by
  rw [eval_eq_sum_range' (natDegree_map_le.trans_lt lt),Finset.sum_range] at ok
  simp only [coeff_map,pow] at ok
  have h := coefficients_regular hx v (fun i : Fin q => P.coeff i.val) ok
  let V := valuationRing o
  have m : P.map φ ∈ lifts V.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map,pow]
    have u : P.coeff i ∈ V := by
      by_cases e : i < q
      · exact h ⟨i,e⟩
      rw [coeff_eq_zero_of_natDegree_lt (lt.trans_le (le_of_not_gt e))]
      exact V.zero_mem
    exact ⟨⟨_,V.pow_mem u _⟩,rfl⟩
  obtain ⟨R,e⟩ := (mem_lifts _).mp m
  let y : V := ⟨x,Or.inr (show 0 ≤ o.v x by omega)⟩
  have eq : (taylor y R).map V.subtype = taylor x (P.map φ) := by
    rw [map_taylor,e]
    rfl
  rw [← eq,coeff_map]
  exact ((taylor y R).coeff j).property

end CatLib.Frobenius.External.Companion.Affine.Jets
