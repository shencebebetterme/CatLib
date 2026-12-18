/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:00:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TracePolynomial

/-! # Obstruction primes on orbits with rational dependence

A trace matrix entry replaces a coordinate functional. Its reduced
numerator is the only extra integer needed for the common-prime test.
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


open Residue Polynomial
open scoped Polynomial
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

theorem entry_one (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) :
    entry n x x = 1 := by
  obtain ⟨_,_,eq⟩ := entry_projector n x
  have h := reads_full full (Pi.single x 1) (entry n x) eq
  have hit : x ∈ O n x := mem_filter.mpr ⟨mem_univ _,(piece_eq_iff n x x).mp rfl⟩
  rw [sum_eq_single_of_mem x hit] at h
  · simp at h
    exact_mod_cast h
  intro i _ ne
  simp [ne]

theorem entry_decompose (hy : y ∈ piece C n x) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ (τ : Fin (degree (T n)) → (A)) (u : Fin (degree (T n)) → ℂ),
      (∀ j, IsIntegral ℤ (u j)) ∧
      (entry n x y : ℂ) * D s = ∑ j, u j * τ j (d x * d y) := by
  obtain ⟨τ,h,_⟩ := entry_projector n x
  refine ⟨τ,fun j => D s / τ j (weight C n x),fun j => integral_factor s n x _,?_⟩
  rw [h y hy,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_div₀]
  ring

theorem entry_divide (hy : y ∈ piece C n x) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {w : ℂ} (clear : ∀ σ : A, IsIntegral ℤ (σ (d x * d y) / w)) :
    IsIntegral ℤ ((entry n x y : ℂ) * D s / w) := by
  obtain ⟨τ,u,ok,e⟩ := entry_decompose hy s
  rw [e,sum_div]
  apply IsIntegral.sum
  intro j _
  rw [mul_div_assoc]
  exact (ok j).mul (clear _)

theorem entry_escapes (test : ScalarTest s V l b) (prime : l.Prime)
    (hy : y ∈ piece C n x) (hit : ¬ (l : ℤ) ∣ (entry n x y).num) :
    ∃ σ : A, Escapes b l (σ (d x * d y)) := by
  obtain ⟨τ,u,ok,e⟩ := entry_decompose hy s
  let q := entry n x y
  have num : (q.num : ℂ) = (q.den : ℂ) * (q : ℂ) := by
    exact_mod_cast q.den_mul_eq_num.symm
  apply escapes_of_sum test prime (τ := τ) (u := fun j => (q.den : ℂ) * u j)
    (fun j => (isIntegral_natCast _).mul (ok j)) _ hit
  rw [num,mul_assoc,show (q : ℂ) * D s = _ from e,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem entry_num {w : ℂ} (q : ℚ) (h : IsIntegral ℤ ((q : ℂ) * w)) :
    IsIntegral ℤ ((q.num : ℂ) * w) := by
  have eq : (q.num : ℂ) = (q.den : ℂ) * (q : ℂ) := by
    exact_mod_cast q.den_mul_eq_num.symm
  rw [eq,mul_assoc]
  exact (isIntegral_natCast _).mul h

theorem entry_of_dNumber (hy : y ∈ piece C n x) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) :
    IsIntegral ℤ ((entry n x y : ℂ) * (D s / d x)) := by
  rw [← mul_div_assoc]
  apply entry_divide hy
  intro σ
  rw [map_mul,mul_div_right_comm]
  exact (conjugate_ratio s dn σ).mul ((dim_integral C y).map σ.toRingEquiv.toRingHom.toIntAlgHom)

theorem entry_prime (test : ScalarTest s V l b) (out : x ∉ V)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) (hy : y ∈ piece C n x) :
    (l : ℤ) ∣ (entry n x y).num := by
  apply (test.global _).mp
  have h := (entry_num _ (entry_of_dNumber hy s dn)).mul ((test.support x).mp out)
  rwa [mul_assoc,div_mul_div_cancel₀ ((signed_weights C).nonzero x),← mul_div_assoc] at h

theorem entry_polynomial (n : ℕ) (x : I) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {g : ℤ[X]} (mon : g.Monic) (nz : g.coeff 0 ≠ 0)
    (root : aeval (squaredNormOfIso ℂ (s x)) g = 0)
    (clear : ClearsPolynomial g 1) :
    IsIntegral ℤ ((entry n x x : ℂ) * D s / d x) := by
  apply entry_divide ((piece_eq_iff n x x).mp rfl)
  intro σ
  rw [norm_eq C s] at root
  simpa only [one_pow,Int.cast_one,one_mul,sq] using clear_conjugate mon nz clear root σ

theorem entry_denominator (test : ScalarTest s V l b) (prime : l.Prime)
    (hit : ¬ (l : ℤ) ∣ (entry n x x).num) (out : x ∉ V)
    {g : ℤ[X]} (mon : g.Monic) (nz : g.coeff 0 ≠ 0)
    (root : aeval (squaredNormOfIso ℂ (s x)) g = 0) :
    ∃ i ≤ g.natDegree, l ∣ denominator g i := by
  obtain ⟨σ,e⟩ := entry_escapes test prime ((piece_eq_iff n x x).mp rfl) hit
  rw [norm_eq C s] at root
  rw [← sq] at e
  have h : l ∣ denominatorProduct g := by
    exact_mod_cast (Nat.prime_iff_prime_int.mp prime).dvd_of_dvd_pow
      (e.separates test out _ (clear_conjugate mon nz (clears_product g) root σ))
  obtain ⟨i,hi,dv⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff (denominator g)).mp h
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),dv⟩

end CatLib.Frobenius.Tower.OrbitDegree
