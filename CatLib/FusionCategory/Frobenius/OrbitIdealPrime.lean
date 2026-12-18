/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:18:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitIdealIndex
public import CatLib.FusionCategory.Frobenius.OrbitIdealTransport

/-! # A square factor at one prime on every adjoint orbit -/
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
open scoped NumberField
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "h" => relativeMass (B) (hu)
local notation "k" => orbitIndex (B)
local notation "D" => categoricalDimOfIso ℂ

theorem of_absorbed_norm (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (absorb : ∀ m : ℕ, m ^ 2 ∣ normSize n x → m ^ 2 ∣ allowance n x) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨c,m,fac⟩ := norm_family n x
  obtain ⟨e,clear⟩ := fac x ((piece_eq_iff ..).mp rfl)
  exact of_orbit_denominator s x x n clear (absorb (m x) ⟨c,e⟩)

theorem of_squarefree_norm (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (sf : Squarefree (normSize n x)) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_absorbed_norm n s
  intro m dv
  exact ((sf m (by rwa [← sq])).pow _).dvd

variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

theorem scalar_prime (test : ScalarTest s V l b) (out : x ∉ V) {r : ℤ}
    (ok : IsIntegral ℤ ((r : ℂ) * (D s ^ 2 / squaredNormOfIso ℂ (s x)))) :
    (l : ℤ) ∣ r := by
  have half : IsIntegral ℤ ((r : ℂ) * D s / d x) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [div_pow,mul_pow,mul_div_assoc,sq ((r : ℂ)),mul_assoc]
    rw [norm_eq C s] at ok
    exact (isIntegral_intCast r).mul ok
  have h' := half.mul ((test.support x).mp out)
  rw [div_mul_div_cancel₀ ((signed_weights C).nonzero x)] at h'
  exact (test.global _).mp h'

theorem allowance_prime (test : ScalarTest s V l b) (out : x ∉ V)
    {m : ℕ} (clear : ∀ y ∈ piece C n x, IsIntegral ℤ ((m : ℂ) * (d y / d x)))
    (r : ℕ) (dv : m ^ 2 ∣ r * allowance n x) : l ∣ r := by
  have div : (m : ℤ)^2 ∣ (r : ℤ) * k x n * k (fusionUnitClass ℂ) n := by
    rw [stage_index x n,Nat.cast_mul]
    have h' : (m : ℤ)^2 ∣ (r : ℤ) * ((k x n : ℤ)^2 * (h x n : ℤ)) := by
      unfold allowance at dv
      exact_mod_cast dv
    convert h' using 1
    ring
  have ans := indexed_sum s x x (fusionUnitClass ℂ) n n (r : ℤ)
    (fun i hi => ⟨m,div,by simpa only [Int.cast_natCast] using clear i hi⟩)
  exact_mod_cast scalar_prime test out ans

end CatLib.Frobenius.Tower.OrbitDegree
