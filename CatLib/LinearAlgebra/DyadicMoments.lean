/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:40:18 +08:00
-/
module

public import CatLib.LinearAlgebra.DyadicMomentWeights
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Ring

/-! # Codegrees from dyadic moments

Clear the common denominator before applying dyadic weight recovery.
This only requires nonzero codegrees, even at a ramified prime dividing
some of the denominators.
-/

@[expose] public section
namespace CatLib
open Matrix Finset NumberField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integral character values and integral, nonzero denominators are
sufficient for recovery of the denominators from congruent moments. -/
theorem dyadic_denominators_eq {R : Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R]
    (φ : R →+* ℂ) (inj : Function.Injective φ)
    (P : Ideal R) [P.IsMaximal] (two : (2 : R) ∈ P) (A B : Matrix ι ι R)
    (same : ∀ i j, A i j - B i j ∈ P) (unit : A.det ∉ P)
    (D E : ι → ℂ) (d e : ι → R) (hd : ∀ i, φ (d i) = D i) (he : ∀ i, φ (e i) = E i)
    (d0 : ∀ i, D i ≠ 0) (e0 : ∀ i, E i ≠ 0)
    (t : ι → ℕ → ℕ) (div : ∃ v : ℕ, ∀ j n, 2^(n-v) ∣ t j n)
    (mom : ∀ j n, (∑ i, (φ (A i j)^(2^n)/D i - φ (B i j)^(2^n)/E i)) = (t j n : ℂ)) :
    D = E := by
  obtain ⟨c,dvd⟩ := div
  let f (i : ι) := d i * e i
  let r (i : ι) := ∏ j ∈ univ.erase i, f j
  let C := ∏ i, f i
  let u (i : ι) := e i * r i
  let v (i : ι) := d i * r i
  have de (i) : d i * e i * r i = C := univ.mul_prod_erase f (mem_univ i)
  have uval (i) : φ (u i) = φ C / D i := by
    rw [eq_div_iff (d0 i),← hd,← map_mul]
    apply congrArg
    rw [mul_comm,← de]
    exact (mul_assoc _ _ _).symm
  have vval (i) : φ (v i) = φ C / E i := by
    rw [eq_div_iff (e0 i),← he,← map_mul]
    apply congrArg
    rw [mul_comm,← de,mul_comm (d i) (e i)]
    exact (mul_assoc _ _ _).symm
  have eq : u = v := by
    refine dyadic_weights_eq P two A B same unit u v c fun j n => ?_
    have clear : (∑ i, (A i j^(2^n)*u i - B i j^(2^n)*v i)) = C*(t j n : R) := by
      apply inj
      rw [map_sum,map_mul,map_natCast,← mom,Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_sub,map_mul φ _ (u i),map_mul φ _ (v i),map_pow,map_pow,uval,vval]
      ring
    rw [clear]
    apply (P^(n-c)).mul_mem_left
    have hdvd : (2 : R)^(n-c) ∣ (t j n : R) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_dvd_cast (α := R) (dvd j n))
    exact (P^(n-c)).mem_of_dvd hdvd (Ideal.pow_mem_pow two _)
  funext i
  have nz : r i ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    have good : φ (f j) ≠ 0 := by
      rw [show f j = d j * e j from rfl,map_mul,hd,he]
      exact mul_ne_zero (d0 j) (e0 j)
    exact fun z => good (by rw [z,map_zero])
  rw [← hd,← he]
  exact congrArg φ (mul_right_cancel₀ nz (congrFun eq.symm i))

/-- Codegree recovery in a number field for two character tables with
matching rows at a prime above two. -/
theorem dyadic_codegrees_eq (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (two : (2 : 𝓞 K) ∈ P)
    (A B : Matrix ι ι (𝓞 K)) (same : ∀ i j, A i j - B i j ∈ P) (unit : A.det ∉ P)
    (D E : ι → ℂ) (d : ∀ i, D i = ∑ j, ((A i j : K) : ℂ)^2)
    (e : ∀ i, E i = ∑ j, ((B i j : K) : ℂ)^2) (d0 : ∀ i, D i ≠ 0) (e0 : ∀ i, E i ≠ 0)
    (t : ι → ℕ → ℕ) (div : ∃ v : ℕ, ∀ j n, 2^(n-v) ∣ t j n)
    (mom : ∀ j n, (∑ i, (((A i j : K) : ℂ)^(2^n)/D i -
      ((B i j : K) : ℂ)^(2^n)/E i)) = (t j n : ℂ)) :
    D = E := by
  let : NumberField K := .mk
  let φ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  refine dyadic_denominators_eq φ (K.val.injective.comp RingOfIntegers.coe_injective)
    P two A B same unit D E (fun i => ∑ j, A i j ^ 2) (fun i => ∑ j, B i j ^ 2)
    ?_ ?_ d0 e0 t div mom
  · intro i
    rw [d,map_sum]
    exact sum_congr rfl fun j _ => map_pow φ _ _
  · intro i
    rw [e,map_sum]
    exact sum_congr rfl fun j _ => map_pow φ _ _

end CatLib
