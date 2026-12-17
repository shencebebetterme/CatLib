/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:28:05 +08:00
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Tactic.Linarith

/-! # Killing the high multidegrees of a cokernel

The last argument of Proposition 3.1 works for arbitrary finite sets
of multihomogeneous generators. Select all variables whose exponents
are at least the annihilating power. A large total in each coordinate
forces the selected variables to have full support.
-/

@[expose] public section
namespace CatLib.Frobenius.Hochschild
open Finset

variable {I J L : Type*} [Fintype J] (d : J → I → ℕ)

/-- Multidegree of a monomial in generators of degrees `d`. -/
def degree (e : J → ℕ) (i : I) : ℕ := ∑ j, e j * d j i

/-- The same subproduct can be removed `h` times. -/
theorem full_support (e : J → ℕ) (h : ℕ)
    (high : ∀ i, h * (∑ j, d j i) < degree d e i) :
    ∃ b : J → ℕ, (∀ j, b j * h ≤ e j) ∧ ∀ i, 0 < degree d b i := by
  let b (j : J) := if h ≤ e j then 1 else 0
  refine ⟨b, fun j ↦ ?_, fun i ↦ ?_⟩
  · dsimp [b]
    split <;> simp_all
  · by_contra! hn
    apply (high i).not_ge
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    by_cases hj' : h ≤ e j
    · have hz : b j * d j i ≤ 0 :=
        (single_le_sum (f := fun a ↦ b a * d a i) (fun a _ ↦ Nat.zero_le _) hj).trans hn
      have hd : d j i = 0 := by simpa [b, hj'] using hz
      simp [hd]
    exact Nat.mul_le_mul_right _ (le_of_not_ge hj')

variable {R : Type*} [CommRing R] (x : J → R) (a : Ideal R)
    (inside : ∀ b : J → ℕ, (∀ i, 0 < degree d b i) → (∏ j, x j ^ b j) ∈ a)

include inside in
theorem monomial_mem_power (e : J → ℕ) (h : ℕ)
    (high : ∀ i, h * (∑ j, d j i) < degree d e i) :
    (∏ j, x j ^ e j) ∈ a ^ h := by
  obtain ⟨b, hb, pos⟩ := full_support d e h high
  have dvd : (∏ j, x j ^ b j) ^ h ∣ (∏ j, x j ^ e j) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro j _
    rw [← pow_mul]
    exact pow_dvd_pow _ (hb j)
  obtain ⟨z, hz⟩ := dvd
  rw [hz, mul_comm]
  exact (a ^ h).mul_mem_left z (Ideal.pow_mem_pow (inside b pos) h)

variable {k M N : Type*} [Field k] [Algebra k R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    (s : L → I → ℕ) (y : L → N)

/-- The degree α piece is generated over k by monomial multiples of
the homogeneous module generators, with their degree shifts. -/
def GeneratedInDegrees (piece : (I → ℕ) → Submodule k N) : Prop :=
  ∀ α, piece α ≤ Submodule.span k {z | ∃ (l : L) (e : J → ℕ),
    (∀ i, s l i + degree d e i = α i) ∧ z = (∏ j, x j ^ e j) • y l}

include inside in
theorem high_degree_of_annihilator [Fintype I] [Fintype L] (f : M →ₗ[R] N)
    (piece : (I → ℕ) → Submodule k N) (gen : GeneratedInDegrees d x s y piece)
    (h : ℕ) (kill : ∀ r ∈ a ^ h, ∀ z : N, r • z ∈ LinearMap.range f) :
    ∃ bound : ℕ, ∀ α, (∀ i, bound ≤ α i) →
      piece α ≤ (LinearMap.range f).restrictScalars k := by
  let width (i : I) := (∑ l, s l i) + h * (∑ j, d j i)
  refine ⟨univ.sup width + 1, fun α hα ↦ (gen α).trans (Submodule.span_le.mpr ?_)⟩
  rintro z ⟨l, e, he, rfl⟩
  apply kill _ (monomial_mem_power d x a inside e h _) (y l)
  intro i
  have h₁ : width i < α i := lt_of_le_of_lt (le_sup (f := width) (mem_univ i)) (hα i)
  have h₂ : s l i ≤ ∑ j, s j i := single_le_sum (f := fun j ↦ s j i)
    (fun j _ ↦ Nat.zero_le _) (mem_univ l)
  dsimp only [width] at h₁
  rw [← he i] at h₁
  exact lt_of_add_lt_add_left ((Nat.add_le_add_right h₂ _).trans_lt h₁)

end CatLib.Frobenius.Hochschild
