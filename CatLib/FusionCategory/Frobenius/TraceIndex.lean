/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:04:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceContent

/-! # Absorbing the integer content into the categorical orbit index -/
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


open Residue
local notation "D" => categoricalDimOfIso ℂ
local notation "idx" n:arg x:arg => orbitIndex (B) x n

theorem weight_ratio (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (n : ℕ) (x : I) (σ : A) : IsIntegral ℤ (weight C n x / σ (weight C n x)) := by
  have ratio := (isDNumber_iff_integral_ratios (intrinsicDimension_isIntegral s)).mp
    (intrinsicDimension_isDNumber s) σ
  have ne := categoricalDimOfIso_ne_zero ℂ s
  rw [index_weight s x n] at ne ratio
  rw [map_mul,map_natCast,mul_div_mul_left _ _ (left_ne_zero_of_mul ne)] at ratio
  exact ratio

theorem entry_weight (hy : y ∈ piece C n x) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (clear : ∀ σ : A, IsIntegral ℤ (σ (d x * d y) / d x)) :
    IsIntegral ℤ ((entry n x y : ℂ) * (weight C n x / d x)) := by
  obtain ⟨τ,e,_⟩ := entry_projector n x
  rw [e y hy,sum_mul]
  apply IsIntegral.sum
  intro j _
  rw [map_div₀]
  convert (weight_ratio s n x (τ j)).mul (clear (τ j)) using 1
  ring

/-- k generates the multiplier ideal for W/d_x. It divides every row
numerator and the dimension in the integral span of each such orbit. -/
theorem weight_content (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) :
    ∃ k : ℤ, k ≠ 0 ∧
      (∀ m : ℤ, k ∣ m ↔ IsIntegral ℤ ((m : ℂ) * (weight C n x / d x))) ∧
      (∀ y ∈ piece C n x, k ∣ (entry n x y).num) ∧
      (∃ z : I → ℤ, d x = (k : ℂ) * ∑ y ∈ O n x, (z y : ℂ) * d y) ∧
      IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (k : ℂ)^2) := by
  obtain ⟨k,hk⟩ := multiplier_ideal (weight C n x / d x)
  have dv (y : I) (hy : y ∈ piece C n x) : k ∣ (entry n x y).num := by
    apply (hk _).mpr
    apply entry_num
    apply entry_weight hy s
    intro σ
    rw [map_mul,mul_div_right_comm]
    exact (conjugate_ratio s dn σ).mul ((dim_integral C y).map σ.toRingEquiv.toRingHom.toIntAlgHom)
  have row := row_content dv
  have nz : k ≠ 0 := by
    obtain ⟨z,e⟩ := row
    intro zero
    exact (signed_weights C).nonzero x (by simpa [zero] using e)
  refine ⟨k,nz,hk,dv,row,?_⟩
  rw [norm_eq C s,← div_pow]
  exact (content_integral nz dv).pow 2

theorem of_content_index (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x)))
    (absorb : ∀ k : ℤ, k ≠ 0 → IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (k : ℂ)^2) →
      k ∣ (idx n x : ℤ)) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨k,nz,hk,_,_,ok⟩ := weight_content n s dn
  have h := (hk _).mp (absorb k nz ok)
  rw [Int.cast_natCast,← mul_div_assoc,← index_weight s x n] at h
  rw [norm_eq C s,← div_pow]
  exact h.pow 2

variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

/-- After cancellation against the orbit index the same prime must
still divide the remaining content factor. -/
def Excess (n : ℕ) (x : I) (l : ℕ) : Prop :=
  ∃ k : ℤ, k ≠ 0 ∧
    (∀ r : ℤ, k ∣ r * (idx n x : ℤ) → (l : ℤ) ∣ r) ∧
    (∀ y ∈ piece C n x, k ∣ (entry n x y).num) ∧
    ∃ z : I → ℤ, d x = (k : ℂ) * ∑ y ∈ O n x, (z y : ℂ) * d y

theorem index_excess (test : ScalarTest s V l b) (out : x ∉ V)
    {k : ℤ} (hk : ∀ m : ℤ, k ∣ m ↔ IsIntegral ℤ ((m : ℂ) * (weight C n x / d x))) :
    ∀ r : ℤ, k ∣ r * (idx n x : ℤ) → (l : ℤ) ∣ r := by
  intro r h
  have ok := (hk _).mp h
  rw [Int.cast_mul,Int.cast_natCast,mul_assoc,← mul_div_assoc (idx n x : ℂ),
    ← index_weight s x n,← mul_div_assoc] at ok
  apply (test.global _).mp
  have clear := ok.mul ((test.support x).mp out)
  rwa [div_mul_div_cancel₀ ((signed_weights C).nonzero x)] at clear

theorem excess_of_dNumber (test : ScalarTest s V l b) (out : x ∉ V)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) (n : ℕ) :
    Excess n x l := by
  obtain ⟨k,nz,hk,dv,row,_⟩ := weight_content n s dn
  exact ⟨k,nz,index_excess test out hk,dv,row⟩

open Polynomial
open scoped Polynomial

/-- Every annihilator and every admissible rescaling gives a multiplier
for the orbit weight, before multiplying by the orbit index. -/
theorem polynomial_multiplier (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {g : ℤ[X]} (mon : g.Monic) (nz : g.coeff 0 ≠ 0)
    (root : aeval (squaredNormOfIso ℂ (s x)) g = 0)
    {m : ℤ} (clear : ClearsPolynomial g m) :
    IsIntegral ℤ ((((entry n x x).num * m ^ (g.natDegree+1) : ℤ) : ℂ) * (weight C n x / d x)) := by
  rw [Int.cast_mul,mul_assoc]
  apply entry_num
  obtain ⟨τ,e,_⟩ := entry_projector n x
  rw [norm_eq C s] at root
  rw [e x ((piece_eq_iff n x x).mp rfl),sum_mul]
  apply IsIntegral.sum
  intro j _
  rw [map_div₀,← sq]
  convert (weight_ratio s n x (τ j)).mul (clear_conjugate mon nz clear root (τ j)) using 1
  ring

theorem of_polynomial_index (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {g : ℤ[X]} (mon : g.Monic) (nz : g.coeff 0 ≠ 0)
    (root : aeval (squaredNormOfIso ℂ (s x)) g = 0)
    {m : ℤ} (clear : ClearsPolynomial g m)
    (dv : (entry n x x).num * m ^ (g.natDegree+1) ∣ (idx n x : ℤ)) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨k,hk⟩ := multiplier_ideal (weight C n x / d x)
  have h := (hk _).mp (((hk _).mpr (polynomial_multiplier n s mon nz root clear)).trans dv)
  rw [Int.cast_natCast,← mul_div_assoc,← index_weight s x n] at h
  rw [norm_eq C s,← div_pow]
  exact h.pow 2

/-- One common divisor of all the polynomial multipliers still has an
obstruction at the same prime after cancellation against the index. -/
def PolynomialExcess (n : ℕ) (x : I) (l : ℕ) : Prop :=
  ∃ k : ℤ, (∀ r : ℤ, k ∣ r * (idx n x : ℤ) → (l : ℤ) ∣ r) ∧
    ∀ g : ℤ[X], g.Monic → g.coeff 0 ≠ 0 → aeval (d x ^ 2) g = 0 →
      ∀ m : ℤ, ClearsPolynomial g m → k ∣ (entry n x x).num * m ^ (g.natDegree+1)

theorem polynomial_excess (test : ScalarTest s V l b) (out : x ∉ V) (n : ℕ) :
    PolynomialExcess n x l := by
  obtain ⟨k,hk⟩ := multiplier_ideal (weight C n x / d x)
  refine ⟨k,index_excess test out hk,?_⟩
  intro g mon nz root m clear
  rw [← norm_eq C s] at root
  exact (hk _).mpr (polynomial_multiplier n s mon nz root clear)

/-- Tests on all missing labels, including orbits with rational relations. -/
def EntryTest (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (V : Set I) (l : ℕ) : Prop :=
  ArithmeticTest s V l ∧ ∀ n x, x ∉ V →
    PolynomialExcess n x l ∧
    (IsDNumber (squaredNormOfIso ℂ (s x)) → Excess n x l) ∧
    (∀ y ∈ piece C n x, ¬ (l : ℤ) ∣ (entry n x y).num →
      ∃ σ : A, ∀ i ∉ V, Escapes (d i) l (σ (d x * d y))) ∧
    (¬ (l : ℤ) ∣ (entry n x x).num →
      ∀ g : ℤ[X], g.Monic → g.coeff 0 ≠ 0 → aeval (squaredNormOfIso ℂ (s x)) g = 0 →
        ∃ i ≤ g.natDegree, l ∣ denominator g i)

theorem entry_test (test : ScalarTest s V l b) (prime : l.Prime) : EntryTest s V l := by
  refine ⟨arithmetic_test test prime,fun n x out =>
    ⟨polynomial_excess test out n,fun dn => excess_of_dNumber test out dn n,?_,fun hit _ => entry_denominator test prime hit out⟩⟩
  intro y hy hit
  obtain ⟨σ,e⟩ := entry_escapes test prime hy hit
  exact ⟨σ,fun _ hi => e.separates test hi⟩

end CatLib.Frobenius.Tower.OrbitDegree
