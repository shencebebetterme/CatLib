/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:54:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceNorm
public import CatLib.NumberTheory.DNumberSufficiency

/-! # Testing monic integer polynomials on a full orbit

Allow one more power than in Ostrik's coefficient test. This bounds
ratios with a squared numerator. The integer m allows the same test
to be run away from a given set of rational primes.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Polynomial Residue
open scoped Polynomial

def ClearsPolynomial (g : ℤ[X]) (m : ℤ) : Prop :=
  ∀ i ≤ g.natDegree,
    g.coeff 0 ^ i ∣ (m ^ i * g.coeff (g.natDegree-i)) ^ (g.natDegree+1)

theorem square_of_polynomial {g : ℤ[X]} {m : ℤ} (mon : g.Monic)
    (nz : g.coeff 0 ≠ 0) (clear : ClearsPolynomial g m)
    {u v : ℂ} (hu : aeval u g = 0) (hv : aeval v g = 0) :
    IsIntegral ℤ ((m : ℂ)^(g.natDegree+1) * (u^2/v)) := by
  by_cases zero : m = 0
  · simp [zero,isIntegral_zero]
  by_cases vn : v = 0
  · simp [vn,isIntegral_zero]
  have mn : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr zero
  obtain ⟨t,ht,tn,all⟩ := scaled_factors_of_coeff_dvd mon nz (Nat.succ_pos _) m clear
  obtain ⟨w,iw,eq⟩ := (all v hv).2
  have h := ((all u hu).1.pow 2).mul iw
  convert h using 1
  apply mul_left_cancel₀ (mul_ne_zero (div_ne_zero mn tn) vn)
  rw [mul_left_comm _ (_ ^ 2) w,eq,← ht,div_pow, pow_succ t,pow_succ (m : ℂ)]
  field_simp

theorem clear_conjugate {g : ℤ[X]} {m : ℤ} (mon : g.Monic)
    (nz : g.coeff 0 ≠ 0) (clear : ClearsPolynomial g m)
    {y : ℂ} (hy : aeval (y ^ 2) g = 0) (σ : A) :
    IsIntegral ℤ ((m ^ (g.natDegree+1) : ℤ) * σ (y^2) / y) := by
  have hσ : aeval (σ (y^2)) g = 0 :=
    (aeval_algHom_apply (σ.toAlgHom.restrictScalars ℤ) (y^2) g).trans (by simp [hy])
  have h := square_of_polynomial mon nz clear hσ hy
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [Int.cast_pow,div_pow,mul_pow, sq ((m : ℂ) ^ _),mul_assoc,mul_div_assoc,mul_div_assoc]
  exact ((isIntegral_intCast m).pow _).mul h

theorem of_polynomial
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {g : ℤ[X]} (mon : g.Monic) (nz : g.coeff 0 ≠ 0)
    (root : aeval (squaredNormOfIso ℂ (s x)) g = 0)
    (clear : ClearsPolynomial g 1) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  rw [norm_eq C s] at root
  apply of_conjugates full
  intro σ
  simpa using clear_conjugate mon nz clear root σ

theorem polynomial_prime {V : Set I} {l : ℕ} {b : ℂ}
    (test : ScalarTest s V l b) (prime : l.Prime)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) (out : x ∉ V)
    {g : ℤ[X]} (mon : g.Monic) (nz : g.coeff 0 ≠ 0)
    (root : aeval (squaredNormOfIso ℂ (s x)) g = 0)
    {m : ℤ} (clear : ClearsPolynomial g m) : (l : ℤ) ∣ m := by
  obtain ⟨σ,_,all⟩ := escape_full test prime full
  rw [norm_eq C s] at root
  exact (Nat.prime_iff_prime_int.mp prime).dvd_of_dvd_pow
    (all x out _ (clear_conjugate mon nz clear root σ))


/-- The denominator in the i-th descending coefficient test after cancellation. -/
def denominator (g : ℤ[X]) (i : ℕ) : ℕ :=
  (g.coeff 0 ^ i).natAbs / Nat.gcd (g.coeff 0 ^ i).natAbs
    (g.coeff (g.natDegree-i) ^ (g.natDegree+1)).natAbs

def denominatorProduct (g : ℤ[X]) : ℕ :=
  ∏ i ∈ range (g.natDegree+1), denominator g i

theorem cancelled (u v : ℤ) :
    u ∣ ((u.natAbs / Nat.gcd u.natAbs v.natAbs : ℕ) : ℤ) * v := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast]
  obtain ⟨c,hc⟩ := Nat.gcd_dvd_right u.natAbs v.natAbs
  exact ⟨c,by
    conv_lhs => rhs; rw [hc]
    rw [← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]⟩

theorem clears_product (g : ℤ[X]) : ClearsPolynomial g (denominatorProduct g) := by
  intro i hi
  by_cases zero : i = 0
  · simp [zero]
  rw [mul_pow,← pow_mul]
  have dv : (denominator g i : ℤ) ∣ (denominatorProduct g : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem (denominator g) (mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (cancelled (g.coeff 0 ^ i) (g.coeff (g.natDegree-i) ^ (g.natDegree+1))).trans
    (mul_dvd_mul_right (dv.trans (dvd_pow_self _ (Nat.mul_ne_zero zero (Nat.succ_ne_zero _)))) _)

theorem prime_denominator {V : Set I} {l : ℕ} {b : ℂ}
    (test : ScalarTest s V l b) (prime : l.Prime)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) (out : x ∉ V)
    {g : ℤ[X]} (mon : g.Monic) (nz : g.coeff 0 ≠ 0)
    (root : aeval (squaredNormOfIso ℂ (s x)) g = 0) :
    ∃ i ≤ g.natDegree, l ∣ denominator g i := by
  have h : l ∣ denominatorProduct g := by
    exact_mod_cast polynomial_prime test prime full out mon nz root (clears_product g)
  obtain ⟨i,hi,dv⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff (denominator g)).mp h
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),dv⟩

/-- Arithmetic restrictions at the same rational prime for all missing labels. -/
def ArithmeticTest (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (V : Set I) (l : ℕ) : Prop :=
  TraceTest s V l ∧ ∀ n x, x ∉ V →
    (IsDNumber (squaredNormOfIso ℂ (s x)) → ∀ z, Reads n x z → (l : ℤ) ∣ z x) ∧
    ((O n x).card ≤ finrank ℚ (orbitSpan n x) →
      (∀ m : ℤ, IsIntegral ℤ ((m : ℂ) * normRatio (squaredNormOfIso ℂ (s x))) → (l : ℤ) ∣ m) ∧
      ∀ g : ℤ[X], g.Monic → g.coeff 0 ≠ 0 → aeval (squaredNormOfIso ℂ (s x)) g = 0 →
        ∃ i ≤ g.natDegree, l ∣ denominator g i)

theorem arithmetic_test {V : Set I} {l : ℕ} {b : ℂ}
    (test : ScalarTest s V l b) (prime : l.Prime) : ArithmeticTest s V l :=
  ⟨trace_test test prime,fun _ _ miss =>
    ⟨fun dn _ read => read.prime_of_dNumber test miss dn,fun full =>
      ⟨prime_of_normRatio test prime full miss,fun _ => prime_denominator test prime full miss⟩⟩⟩

end CatLib.Frobenius.Tower.OrbitDegree
