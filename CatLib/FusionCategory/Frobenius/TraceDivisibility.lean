/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:47:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitProjection
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber

/-! # Divisibility from the conjugates of a single orbit product -/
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


local notation "D" => categoricalDimOfIso ℂ
variable {z : SimpleClass C → ℤ}

def coefficient (n : ℕ) (x : I) (z : I → ℤ) :=
  d x * (∑ y ∈ O n x, (z y : ℂ) * d y)

theorem integral_factor (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (n : ℕ) (x : I) (σ : A) : IsIntegral ℤ (D s / σ (weight C n x)) := by
  have ratio := (isDNumber_iff_integral_ratios (intrinsicDimension_isIntegral s)).mp
    (intrinsicDimension_isDNumber s) σ
  have nz : σ (D s) ≠ 0 := (map_ne_zero σ).mpr (categoricalDimOfIso_ne_zero ℂ s)
  have eq : σ (D s) = (orbitIndex (B) x n : ℂ) * σ (weight C n x) := by
    rw [index_weight s x n,map_mul,map_natCast]
  have e : D s / σ (weight C n x) = D s / σ (D s) * (orbitIndex (B) x n : ℂ) := by
    rw [eq] at nz ⊢
    have ne := left_ne_zero_of_mul nz
    have nw := right_ne_zero_of_mul nz
    field_simp
  rw [e]
  exact ratio.mul (isIntegral_natCast _)

theorem Reads.decompose (read : Reads n x z) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ (τ : Fin (degree (T n)) → (A)) (u : Fin (degree (T n)) → ℂ),
      (∀ j, IsIntegral ℤ (u j)) ∧
      (z x : ℂ) * D s = ∑ j, u j * τ j (coefficient n x z) := by
  obtain ⟨τ,h⟩ := resolution read
  refine ⟨τ,fun j => D s / τ j (weight C n x),fun j => integral_factor s n x _,?_⟩
  rw [h,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [coefficient,map_div₀]
  ring

theorem Reads.divide (read : Reads n x z) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {w : ℂ} (clear : ∀ σ : A, IsIntegral ℤ (σ (coefficient n x z) / w)) :
    IsIntegral ℤ ((z x : ℂ) * D s / w) := by
  obtain ⟨τ,u,ok,e⟩ := read.decompose s
  rw [e,sum_div]
  apply IsIntegral.sum
  intro j _
  rw [mul_div_assoc]
  exact (ok j).mul (clear _)

theorem coefficient_single (n : ℕ) (x : I) :
    coefficient n x (Pi.single x 1) = d x ^ 2 := by
  have hit : x ∈ O n x := mem_filter.mpr ⟨mem_univ _,(piece_eq_iff n x x).mp rfl⟩
  rw [coefficient,sum_eq_single_of_mem x hit]
  · simp [sq]
  intro i _ ne
  simp [ne]

theorem full_divide
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {w : ℂ} (clear : ∀ σ : A, IsIntegral ℤ (σ (d x ^ 2) / w)) :
    IsIntegral ℤ (D s / w) := by
  have ans := (reads_full full (Pi.single x 1)).divide s (w := w)
    (fun σ => by rw [coefficient_single]; exact clear σ)
  simpa using ans

theorem full_of_dNumber
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x))) :
    IsIntegral ℤ (D s / squaredNormOfIso ℂ (s x)) := by
  rw [norm_eq C s] at dn ⊢
  apply full_divide full
  intro σ
  have h := (isDNumber_iff_integral_ratios dn.choose).mp dn σ.symm
  have t : IsIntegral ℤ (σ (d x ^ 2 / σ.symm (d x ^ 2))) :=
    h.map σ.toRingEquiv.toRingHom.toIntAlgHom
  rwa [map_div₀,σ.apply_symm_apply] at t

theorem of_conjugates
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (y : I)
    (clear : ∀ σ : A, IsIntegral ℤ (σ (d x ^ 2) / d y)) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s y)) := by
  rw [norm_eq C s,← div_pow]
  exact (full_divide full s clear).pow 2

end CatLib.Frobenius.Tower.OrbitDegree
