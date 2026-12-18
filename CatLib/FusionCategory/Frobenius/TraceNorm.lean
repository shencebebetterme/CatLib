/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:52:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TracePrime
public import CatLib.FusionCategory.Frobenius.ConjugateSquare

/-! # A norm test for a full orbit and a content test on every orbit -/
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
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}
local notation "D" => categoricalDimOfIso ℂ

theorem of_normRatio
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (test : IsIntegral ℤ (normRatio (squaredNormOfIso ℂ (s x)))) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_conjugates full
  intro σ
  rw [norm_eq C s] at test
  simpa only [Int.cast_one,one_mul] using normRatio_half (dim_integral C x)
    ((signed_weights C).nonzero x) (m := 1) (by simpa using test) σ

theorem prime_of_normRatio (test : ScalarTest s V l b) (prime : l.Prime)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) (out : x ∉ V)
    (m : ℤ) (ok : IsIntegral ℤ ((m : ℂ) * normRatio (squaredNormOfIso ℂ (s x)))) :
    (l : ℤ) ∣ m := by
  obtain ⟨σ,_,all⟩ := escape_full test prime full
  rw [norm_eq C s] at ok
  exact all x out m (normRatio_half (dim_integral C x) ((signed_weights C).nonzero x) ok σ)

theorem conjugate_ratio (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) (σ : A) :
    IsIntegral ℤ (σ (d x) / d x) := by
  rw [norm_eq C s] at dn
  have h := (isDNumber_iff_integral_ratios dn.choose).mp dn σ.symm
  have t : IsIntegral ℤ (σ (d x ^ 2 / σ.symm (d x ^ 2))) :=
    h.map σ.toRingEquiv.toRingHom.toIntAlgHom
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rwa [map_div₀,σ.apply_symm_apply,map_pow,← div_pow] at t

theorem Reads.of_dNumber {z : I → ℤ} (read : Reads n x z)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) :
    IsIntegral ℤ ((z x : ℂ) * D s / d x) := by
  apply read.divide s
  intro σ
  rw [coefficient,map_mul,mul_div_right_comm]
  apply (conjugate_ratio s dn σ).mul
  have h : IsIntegral ℤ (∑ i ∈ O n x, (z i : ℂ) * d i) :=
    IsIntegral.sum _ (fun i _ => (isIntegral_intCast (z i)).mul (dim_integral C i))
  exact h.map σ.toRingEquiv.toRingHom.toIntAlgHom

theorem Reads.prime_of_dNumber {z : I → ℤ} (read : Reads n x z)
    (test : ScalarTest s V l b) (out : x ∉ V)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) :
    (l : ℤ) ∣ z x := by
  apply (test.global _).mp
  have h := (read.of_dNumber s dn).mul ((test.support x).mp out)
  rwa [div_mul_div_cancel₀ ((signed_weights C).nonzero x)] at h

end CatLib.Frobenius.Tower.OrbitDegree
