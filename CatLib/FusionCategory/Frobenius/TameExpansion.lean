/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:08:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderOfTerms
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The pole conditions in a Frobenius expansion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {E : Type} [Field E] {p n : ℕ} {x y : E} {a b : ℤ}

def expand (x : E) (y : Fin p → E) : E :=
  ∑ i : Fin p, x^(i : ℕ) * (y i)^p

def allowance (a v : ℤ) (i : Fin p) := (a + i.val * v) / (p : ℤ)

namespace OrderAt
variable (o : OrderAt E)

theorem expansion_distinct (hp : p.Prime) (ram : ¬(p : ℤ) ∣ o.v x) (f : Fin p → E)
    (i j : Fin p) (hi : x^(i : ℕ) * f i ^ p ≠ 0) (hj : x^(j : ℕ) * f j ^ p ≠ 0)
    (hz : x ≠ 0)
    (h : o.v (x^(i : ℕ) * f i ^ p) = o.v (x^(j : ℕ) * f j ^ p)) :
    i = j := by
  have ni : f i ≠ 0 := fun e => hi (by rw [e,zero_pow hp.ne_zero,mul_zero])
  have nj : f j ≠ 0 := fun e => hj (by rw [e,zero_pow hp.ne_zero,mul_zero])
  rw [o.mul _ _ (pow_ne_zero _ hz) (pow_ne_zero _ ni),
    o.mul _ _ (pow_ne_zero _ hz) (pow_ne_zero _ nj),
    o.pow _ hz,o.pow _ hz,o.pow _ ni,o.pow _ nj] at h
  have dvd : (p : ℤ) ∣ ((i.val : ℤ) - j.val) * o.v x := by
    refine ⟨o.v (f j) - o.v (f i),?_⟩
    rw [sub_mul,mul_sub]
    omega
  have d := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp dvd).resolve_right ram
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  exact Fin.ext (by omega)

theorem term_iff (hp : p.Prime) (hz : x ≠ 0) (i : Fin p) :
    o.AtLeast (-a) (x^(i : ℕ) * y^p) ↔ o.AtLeast (-(allowance a (o.v x) i)) y := by
  by_cases h : y = 0
  · rw [h,zero_pow hp.ne_zero,mul_zero]
    exact iff_of_true (o.zero _) (o.zero _)
  rw [AtLeast,or_iff_right (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ h)),
    o.mul _ _ (pow_ne_zero _ hz) (pow_ne_zero _ h),o.pow _ hz,o.pow _ h,
    AtLeast,or_iff_right h]
  conv_rhs => rw [neg_le]
  rw [allowance,
    Int.le_ediv_iff_mul_le (show 0 < (p : ℤ) from by exact_mod_cast hp.pos)]
  rw [neg_mul,mul_comm (o.v y)]
  omega

theorem expansion_iff (hp : p.Prime) (hz : x ≠ 0) (ram : ¬(p : ℤ) ∣ o.v x) (f : Fin p → E) :
    o.AtLeast (-a) (expand x f) ↔
      ∀ i, o.AtLeast (-(allowance a (o.v x) i)) (f i) := by
  constructor
  · intro h i
    exact (o.term_iff hp hz i).mp
      (o.term (fun j k u v => o.expansion_distinct hp ram f j k u v hz) h i)
  exact fun h => o.sum _ _ fun i _ => (o.term_iff hp hz i).mpr (h i)

theorem allowance_bounds {d v : ℤ}
    (hd : - (n : ℤ) ≤ d ∧ d ≤ n) (hv : - (n : ℤ) ≤ v ∧ v ≤ n) (i : Fin p) :
    - (n : ℤ) ≤ allowance d v i ∧ allowance d v i ≤ n := by
  have hi := i.isLt
  have pos : (0 : ℤ) < p := by omega
  have up : ((i.val : ℤ)+1)*n ≤ (p : ℤ)*n :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have a := mul_le_mul_of_nonneg_left hv.1 (show (0 : ℤ) ≤ i.val from by omega)
  have b := mul_le_mul_of_nonneg_left hv.2 (show (0 : ℤ) ≤ i.val from by omega)
  rw [mul_neg] at a
  rw [add_mul,one_mul,mul_comm (p : ℤ)] at up
  rw [allowance,Int.le_ediv_iff_mul_le pos,Int.ediv_le_iff_le_mul pos,neg_mul]
  omega

theorem regular_allowance (i : Fin p) : allowance 0 1 i = 0 := by
  rw [allowance,mul_one,zero_add]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem AtLeast.natCast (m : ℕ) : o.AtLeast 0 (m : E) := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact o.zero _
  | succ m ih =>
    rw [Nat.cast_succ]
    exact ih.add (.inr o.one.ge)

open Polynomial

theorem taylor_bound {f : Polynomial E} (h : ∀ i, o.AtLeast a (f.coeff i))
    (z : o.AtLeast 0 x) (j : ℕ) : o.AtLeast a ((taylor x f).coeff j) := by
  let d := f.natDegree+1
  have e := f.as_sum_range' d (Nat.lt_succ_self _)
  rw [e,map_sum,finsetSum_coeff]
  apply o.sum
  intro i _
  rw [taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
  have p := (z.pow (i-j)).mul (AtLeast.natCast o (i.choose j))
  exact ((h i).mul p).mono (by simp)

variable [Fact p.Prime] [CharP E p]

theorem polynomial (x : E) (f : Fin p → E) :
    ((ofFn p f).map (_root_.frobenius E p)).eval x = expand x f := by
  have h := ofFn_natDegree_lt (Fact.out : p.Prime).pos f
  rw [eval_eq_sum_range' (natDegree_map_le.trans_lt h),Finset.sum_range,expand]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map,ofFn_coeff_eq_val_of_lt f i.isLt,mul_comm]
  rfl

/-- Recenter at a good parameter to bound every coefficient, including
when the original parameter is a unit at this place. -/
theorem recenter (z : E) (nz : z ≠ 0) (ram : ¬(p : ℤ) ∣ o.v z)
    {c : E} (hc : o.AtLeast 0 c) (e : z + c^p = x)
    (f : Fin p → E) (h : o.AtLeast (-a) (expand x f))
    (bnd : ∀ i : Fin p, allowance a (o.v z) i ≤ b) (j : Fin p) :
    o.AtLeast (-b) (f j) := by
  let P := ofFn p f
  let Q := taylor c P
  have q : Q.natDegree < p := by
    rw [show Q = taylor c P from rfl,natDegree_taylor]
    exact ofFn_natDegree_lt (Fact.out : p.Prime).pos f
  have eq : expand z (toFn p Q) = expand x f := by
    rw [← polynomial,ofFn_comp_toFn_eq_id_of_natDegree_lt q,
      show Q = taylor c P from rfl,map_taylor,taylor_eval,← polynomial,← e]
    rfl
  have m (i : ℕ) : o.AtLeast (-b) (Q.coeff i) := by
    by_cases a : i < p
    · exact ((o.expansion_iff Fact.out nz ram _).mp (eq.symm ▸ h) ⟨i,a⟩).mono (neg_le_neg (bnd _))
    rw [coeff_eq_zero_of_natDegree_lt (q.trans_le (le_of_not_gt a))]
    exact o.zero _
  have r := o.taylor_bound m (x := -c) (by simpa only [AtLeast,neg_eq_zero,o.neg] using hc) j
  dsimp only [Q,P] at r
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,ofFn_coeff_eq_val_of_lt f j.isLt] at r

end OrderAt

end CatLib.Frobenius.External.Companion.Evaluation
