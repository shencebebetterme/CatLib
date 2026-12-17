/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:17:16 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
public import CatLib.NumberTheory.FiniteGaloisAverage
public import CatLib.NumberTheory.FixedIntegers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Mean square of the conjugates of a cyclotomic integer

We work with a finite list of automorphisms valid simultaneously for all
divisors of a conductor. This lets us compare a number and its coefficients
over a smaller cyclotomic ring without changing the averaging convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open scoped ComplexConjugate Classical
open Finset
set_option maxHeartbeats 800000

abbrev Aut := ℂ ≃ₐ[ℚ] ℂ

def R (n : ℕ) := Algebra.adjoin ℤ {z : ℂ | z ^ n = 1}

variable {n m : ℕ} {x y : ℂ}

theorem root_mem (h : x ^ n = 1) : x ∈ R n := Algebra.subset_adjoin h

theorem ring_mono (h : m ∣ n) : R m ≤ R n := by
  apply Algebra.adjoin_mono
  intro z hz
  obtain ⟨a, rfl⟩ := h
  change z ^ (m * a) = 1
  rw [pow_mul, show z ^ m = 1 from hz, one_pow]

theorem ring_ext {σ τ : ℂ →+* ℂ} (h : ∀ z : ℂ, z ^ n = 1 → σ z = τ z)
    (hx : x ∈ R n) : σ x = τ x := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap i => simp
  | add _ _ _ _ a b => rw [map_add, map_add, a, b]
  | mul _ _ _ _ a b => rw [map_mul, map_mul, a, b]

theorem comm (hn : 0 < n) (σ τ : Aut) (hx : x ∈ R n) : σ (τ x) = τ (σ x) := by
  apply ring_ext (σ := σ.toRingEquiv.toRingHom.comp τ.toRingEquiv.toRingHom)
    (τ := τ.toRingEquiv.toRingHom.comp σ.toRingEquiv.toRingHom) _ hx
  intro z hz
  change σ (τ z) = τ (σ z)
  let : NeZero n := ⟨hn.ne'⟩
  let u := Complex.exp (2 * Real.pi * Complex.I / n)
  have hu : IsPrimitiveRoot u n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨k, _, rfl⟩ := hu.eq_pow_of_pow_eq_one hz
  obtain ⟨i, _, hi⟩ := hu.eq_pow_of_pow_eq_one (show σ u ^ n = 1 by rw [← map_pow, hu.pow_eq_one, map_one])
  obtain ⟨j, _, hj⟩ := hu.eq_pow_of_pow_eq_one (show τ u ^ n = 1 by rw [← map_pow, hu.pow_eq_one, map_one])
  rw [map_pow, map_pow, map_pow, map_pow, ← hi, ← hj, map_pow, map_pow, ← hi, ← hj,
    ← pow_mul u i, ← pow_mul u j, Nat.mul_comm i j]

theorem integral (hn : 0 < n) (hx : x ∈ R n) : IsIntegral ℤ x := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    exact ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn.ne',
      by simp [show z ^ n = 1 from hz]⟩
  | algebraMap i => exact isIntegral_algebraMap
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

structure Sample (n : ℕ) where
  pos : 0 < n
  size : ℕ
  nonempty : 0 < size
  g : Fin size → Aut
  perm : ∀ σ : Aut, ∃ π : Equiv.Perm (Fin size), ∀ i x, x ∈ R n → g (π i) x = g i (σ x)

theorem sample (hn : 0 < n) : Nonempty (Sample n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let u := Complex.exp (2 * Real.pi * Complex.I / n)
  have hu : IsPrimitiveRoot u n := Complex.isPrimitiveRoot_exp n hn.ne'
  let a := fun _ : Unit => u
  obtain ⟨s, hs, g, hg⟩ := finite_galois_average a (fun _ => (hu.isIntegral hn).tower_top)
  have sub : R n ≤ (IntermediateField.adjoin ℚ (Set.range a)).toSubalgebra.restrictScalars ℤ := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨k, _, rfl⟩ := hu.eq_pow_of_pow_eq_one hz
    exact pow_mem (IntermediateField.subset_adjoin ℚ (Set.range a) ⟨(), rfl⟩) k
  refine ⟨hn, s, hs, g, fun σ => ?_⟩
  obtain ⟨π, h⟩ := hg σ
  exact ⟨π, fun i z hz => h i z (sub hz)⟩

namespace Sample
variable (A : Sample n)

def mass (x : ℂ) : ℝ := (∑ i, ‖A.g i x‖ ^ 2) / A.size

theorem mass_nonneg (x : ℂ) : 0 ≤ A.mass x := by unfold mass; positivity

theorem mass_le {b : ℝ} (h : ∀ σ : Aut, ‖σ x‖ ^ 2 ≤ b) : A.mass x ≤ b := by
  rw [mass, div_le_iff₀ (Nat.cast_pos.mpr A.nonempty)]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => h (A.g i))

theorem mass_perm (σ : Aut) (hx : x ∈ R n) : A.mass (σ x) = A.mass x := by
  obtain ⟨π, h⟩ := A.perm σ
  unfold mass
  simp_rw [← fun i => h i x hx]
  rw [Equiv.sum_comp π (fun i => ‖A.g i x‖ ^ 2)]

theorem one_le_mass (hx : x ∈ R n) (ne : x ≠ 0) : 1 ≤ A.mass x := by
  have nz (i) : A.g i x ≠ 0 := (map_ne_zero _).mpr ne
  have hi : IsIntegral ℤ (∏ i, A.g i x) := by
    apply IsIntegral.prod
    intro i _
    exact (integral A.pos hx).map ((A.g i).toAlgHom.restrictScalars ℤ)
  obtain ⟨k, hk⟩ := integer_of_fixed_complex hi (fun σ => by
    obtain ⟨π, h⟩ := A.perm σ
    rw [map_prod]
    simp_rw [fun i => comm A.pos σ (A.g i) hx, ← fun i => h i x hx]
    exact Equiv.prod_comp π (fun i => A.g i x))
  have kne : k ≠ 0 := fun e => (prod_ne_zero_iff.mpr (fun i _ => nz i)) (by rw [← hk, e, Int.cast_zero])
  have one : 1 ≤ ∏ i, ‖A.g i x‖ ^ 2 := by
    rw [Finset.prod_pow, ← norm_prod, ← hk, Complex.norm_intCast]
    apply one_le_pow₀
    exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.one_le_abs kne)
  have pos (i) : 0 < ‖A.g i x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (nz i)) _
  have h := Real.log_nonneg one
  rw [Real.log_prod (fun i _ => (pos i).ne')] at h
  have bound := h.trans (sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (pos i)))
  rw [mass, le_div_iff₀ (Nat.cast_pos.mpr A.nonempty), one_mul]
  simpa [sum_sub_distrib] using bound

end Sample
end CatLib.CyclotomicMean
