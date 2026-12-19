/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:01:51 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Orbit

/-! # Lower bounds from a product of conjugates -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
theorem orbit_sq_le (hx : IsIntegral ℤ x) :
    (orbit x).card ≤ 2 * (orbit (x^2)).card := by
  have maps : ∀ y ∈ orbit x, y^2 ∈ orbit (x^2) := by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem_orbit hx).mp hy
    exact (mem_orbit (hx.pow 2)).mpr ⟨σ,map_pow σ x 2⟩
  have e := sum_fiberwise_of_maps_to (g := fun y : ℂ => y^2) maps (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [← e,mul_comm]
  refine le_trans (sum_le_sum (g := fun _ => 2) ?_) (by simp)
  intro w hw
  obtain ⟨σ,rfl⟩ := (mem_orbit (hx.pow 2)).mp hw
  refine (card_le_card (t := {σ x,-σ x}) ?_).trans card_le_two
  intro y hy
  simpa only [mem_insert,mem_singleton,sq_eq_sq_iff_eq_or_eq_neg,map_pow] using (mem_filter.mp hy).2

/-- Lower bound for a nonzero integral value of a Galois-equivariant
function, using the degree of the argument. -/
theorem norm_lower (hx : IsIntegral ℤ x) (f : ℂ → ℂ)
    (comm : ∀ (σ : Aut) y, σ (f y) = f (σ y))
    (int : IsIntegral ℤ (f x)) (nz : f x ≠ 0) {B : ℝ} (one : 1 ≤ B)
    (bound : ∀ σ : Aut, ‖f (σ x)‖ ≤ B) {D : ℕ} (deg : (orbit x).card ≤ D) :
    1 ≤ ‖f x‖ * B^D := by
  have perm (τ : Aut) (z : ℂ) (hz : z ∈ orbit x) : τ z ∈ orbit x := by
    obtain ⟨γ,rfl⟩ := (mem_orbit hx).mp hz
    exact (mem_orbit hx).mpr ⟨γ.trans τ,rfl⟩
  have fixed (σ : Aut) : σ (∏ y ∈ orbit x, f y) = ∏ y ∈ orbit x, f y := by
    rw [map_prod]
    exact prod_bij' (fun z _ => σ z) (fun z _ => σ.symm z)
      (perm σ) (perm σ.symm) (fun z _ => σ.symm_apply_apply z)
      (fun z _ => σ.apply_symm_apply z) (fun z _ => comm σ z)
  have each (y) (hy : y ∈ orbit x) : IsIntegral ℤ (f y) ∧ f y ≠ 0 ∧ ‖f y‖ ≤ B := by
    obtain ⟨σ,rfl⟩ := (mem_orbit hx).mp hy
    refine ⟨?_,?_,bound σ⟩
    · rw [← comm]; exact int.map (σ.toAlgHom.restrictScalars ℤ)
    rw [← comm]; exact (map_ne_zero σ).mpr nz
  obtain ⟨k,hk⟩ := integer_of_fixed_complex (IsIntegral.prod f fun y hy => (each y hy).1) fixed
  have kne : k ≠ 0 := fun e => (prod_ne_zero_iff.mpr (fun y hy => (each y hy).2.1))
    (by rw [← hk,e,Int.cast_zero])
  have lower : 1 ≤ ∏ y ∈ orbit x, ‖f y‖ := by
    rw [← norm_prod,← hk,Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs kne
  have mem : x ∈ orbit x := (mem_orbit hx).mpr ⟨AlgEquiv.refl,rfl⟩
  rw [← mul_prod_erase _ _ mem] at lower
  refine lower.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (prod_le_prod₀ (fun i _ => norm_nonneg (f i)) (g := fun _ => B)
    (fun y hy => (each y (mem_of_mem_erase hy)).2.2)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ one ((card_le_card (erase_subset _ _)).trans deg)
end CatLib.CyclotomicMean
