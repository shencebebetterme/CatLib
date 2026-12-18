/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:21:27 +08:00
-/
module

public import CatLib.NumberTheory.PrimeFourier.Differences
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Field.ZMod

/-! # Nonsingularity of every square minor of the prime Fourier matrix -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeFourier
open Matrix Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {p n : ℕ}

theorem binomial {K : Type*} [Field K] (b : Fin n → ℕ)
    (inj : Function.Injective fun j => (b j : K)) :
    (Matrix.of fun i j : Fin n => ((b j).choose i.val : K)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  let M := Matrix.of fun i j : Fin n => ((b j).choose i.val : K)
  change Function.Injective M.mulVecLin
  apply (injective_iff_map_eq_zero M.mulVecLin).mpr
  intro v e
  have choose (a i : ℕ) : (a:K) * (a.choose i : K) =
      (i+1 : K) * (a.choose (i+1) : K) + i * (a.choose i : K) := by
    have eq := Nat.add_one_mul_choose_eq a i
    rw [Nat.choose_succ_succ] at eq
    have w := congrArg (Nat.cast (R := K)) eq
    push_cast at w
    linear_combination w
  have all (k i : ℕ) (lt : k+i < n) :
      ∑ j, v j * (b j : K)^k * ((b j).choose i : K) = 0 := by
    induction k generalizing i with
    | zero =>
      simpa only [M,mulVecLin_apply,mulVec,dotProduct,of_apply,Pi.zero_apply,pow_zero,mul_one,
        mul_comm] using congrFun e (⟨i,by omega⟩ : Fin n)
    | succ k ih =>
      simp_rw [pow_succ,← mul_assoc]
      have a := congrArg (fun y : K => (i+1 : K)*y) (ih (i+1) (by omega))
      have d := congrArg (fun y : K => (i : K)*y) (ih i (by omega))
      calc
        _ = (i+1 : K)*(∑ j, v j * (b j:K)^k * ((b j).choose (i+1):K)) +
            (i:K)*(∑ j, v j * (b j:K)^k * ((b j).choose i:K)) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          linear_combination v j * (b j : K)^k * choose (b j) i
        _ = 0 := by rw [a,d,mul_zero,mul_zero,zero_add]
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj fun i =>
    by simpa using all i.val 0 (by omega)

theorem specialize (hp : p.Prime) {ζ : ℂ} (prim : IsPrimitiveRoot ζ p)
    (P : Polynomial ℤ) (zero : aeval ζ P = 0) : aeval (1 : ZMod p) P = 0 := by
  let := Fact.mk hp
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd (prim.isIntegral hp.pos) zero
  rw [hQ,← cyclotomic_eq_minpoly prim hp.pos,map_mul,aeval_def,← eval_map,map_cyclotomic,
    eval_one_cyclotomic_prime,ZMod.natCast_self,zero_mul]

def table {R : Type*} [CommRing R] (s : ℕ → R) (b : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => diff s (b j) i.val (s i.val)

theorem det_table {R A : Type*} [CommRing R] [CommRing A] (s : ℕ → R)
    (b : Fin n → ℕ) (f : R →+* A) : f (table s b).det = (table (f ∘ s) b).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact map_diff s _ _ _ _

theorem minor (hp : p.Prime) {ζ : ℂ} (prim : IsPrimitiveRoot ζ p)
    (a : ℕ → ℕ) (b : Fin n → ℕ)
    (ha : Set.InjOn (fun i => ζ ^ a i) (Set.Iio n))
    (hb : Function.Injective fun j => (b j : ZMod p)) (v : Fin n → ℂ)
    (h : ∀ k < n, ∑ j, (ζ ^ a k) ^ b j * v j = 0) : v = 0 := by
  let := Fact.mk hp
  let s (i : ℕ) : Polynomial ℤ := X^(a i)
  have nz : (table (fun i => ζ ^ a i) b).det ≠ 0 := by
    intro z
    have e : aeval ζ (table s b).det = 0 := by
      change (aeval ζ).toRingHom _ = _
      rw [det_table]
      simpa [Function.comp_def,s] using z
    have r := specialize hp prim _ e
    change (aeval (1:ZMod p)).toRingHom _ = _ at r
    rw [det_table] at r
    apply binomial b hb
    simpa [s,Function.comp_def,table,at_one] using r
  apply Matrix.eq_zero_of_mulVec_eq_zero nz
  exact funext fun i => moments _ ha b v h i.val i.isLt

end CatLib.PrimeFourier
