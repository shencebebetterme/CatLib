/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:55:07 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.AdicDifferences
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Separating exponential polynomials by their leading mode

The first coordinate orders modes by their complex size. A logarithmic
coordinate at the auxiliary place resolves ties, giving an additive
ordering without any choice of basis of the group of eigenvalues.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {x y : ℂ} {u v : Samples} {P Q : ℂ[X]}

abbrev OrderValue := ℝ ×ₗ ℝ ×ₗ ℝ

def priority (κ : ℂ ≃+* PadicAlgCl ℓ) (x : ℂ) : OrderValue :=
  toLex (Real.log ‖x‖,toLex ((coord κ x).re,(coord κ x).im))

theorem Near.priority_eq (h : Near κ x) (k : Near κ y) (e : priority κ x = priority κ y) :
    x = y := by
  apply (h.unique k).mp
  apply Complex.ext
  · exact congrArg (fun q : OrderValue => (ofLex (ofLex q).2).1) e
  · exact congrArg (fun q : OrderValue => (ofLex (ofLex q).2).2) e

theorem Near.priority_mul (h : Near κ x) (k : Near κ y) :
    priority κ (x*y) = priority κ x + priority κ y := by
  unfold priority
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.ne) (norm_ne_zero_iff.mpr k.ne),
    h.add k,Complex.add_re,Complex.add_im]
  rfl

theorem priority_pos (κ : ℂ ≃+* PadicAlgCl ℓ) (h : 1 < ‖x‖) : 0 < priority κ x :=
  Prod.Lex.lt_iff.mpr (Or.inl (Real.log_pos h))

def shift : Module.End ℂ Samples where
  toFun f j := f (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wave (x : ℂ) (P : ℂ[X]) : Samples := fun n => P.eval (n:ℂ) * x^n

theorem wave_add (x : ℂ) (P Q : ℂ[X]) : wave x (P+Q) = wave x P + wave x Q := by
  ext1
  simp only [wave,eval_add,add_mul,Pi.add_apply]

theorem wave_mul (x y : ℂ) (P Q : ℂ[X]) : wave x P * wave y Q = wave (x*y) (P*Q) := by
  ext1
  simp only [wave,eval_mul,mul_pow,Pi.mul_apply]
  ring

theorem wave_smul (x a : ℂ) (P : ℂ[X]) : a • wave x P = wave x (C a * P) := by
  ext1
  simp only [wave,eval_mul,eval_C,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem wave_zero (x : ℂ) : wave x 0 = 0 := funext fun n => by simp [wave]

theorem wave_ne (h : x ≠ 0) (q : P ≠ 0) : wave x P ≠ 0 := by
  intro e
  apply q
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨n,rfl⟩
  have a : P.eval (n:ℂ) * x^n = 0 := congrFun e n
  simpa only [Set.mem_ofPred_eq,eval_zero] using
    (mul_eq_zero.mp a).resolve_right (pow_ne_zero _ h)

theorem diff_wave (x : ℂ) (P : ℂ[X]) (n j : ℕ) :
    ((shift - x • 1)^n) (wave x P) j =
      ((fwdDiff (1:ℂ))^[n] (fun z => P.eval z)) j * x^(j+n) := by
  induction n generalizing j with
  | zero => simp [wave]
  | succ n ih =>
    rw [pow_succ',End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply]
    change ((shift - x • 1)^n) (wave x P) (j+1) - x * ((shift - x • 1)^n) (wave x P) j = _
    rw [ih,ih,iterate_succ_apply',fwdDiff,Nat.cast_add,Nat.cast_one,
      show j+1+n = j+n+1 by omega,show j+(n+1) = j+n+1 by omega,pow_succ]
    ring

theorem wave_mem (x : ℂ) (P : ℂ[X]) : wave x P ∈ shift.maxGenEigenspace x := by
  apply (shift.mem_maxGenEigenspace x _).mpr
  refine ⟨P.natDegree+1,funext fun j => ?_⟩
  rw [diff_wave,P.fwdDiff_iter_degree_add_one_eq_zero,Pi.zero_apply,zero_mul,Pi.zero_apply]

end CatLib.Frobenius.Growth.Torus
