/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:20:04 +08:00
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Units in a transitive character table

If a row has squares given by ratios of weights, transitivity
realizes every weight ratio as an entry square. Inverting such a
ratio is just exchanging the two labels.
-/

@[expose] public section
namespace CatLib
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

theorem transitive_row_units {ι : Type*} (u : ι) (π : G → Equiv.Perm ι)
    (full : ∀ i, ∃ σ, π σ u = i) (w : ι → ℂ) (A : ι → ι → ℂ)
    (nz : ∀ i, w i ≠ 0) (square : ∀ i, A u i ^ 2 = w i / w u)
    (weight : ∀ (σ : G) i, σ (w i) = w (π σ i))
    (action : ∀ (σ : G) i j, σ (A i j) = A (π σ i) j)
    (integral : ∀ i j, IsIntegral ℤ (A i j)) (i j : ι) :
    A i j ≠ 0 ∧ IsIntegral ℤ (A i j)⁻¹ := by
  have ratio (σ : G) (a : ι) : A (π σ u) a ^ 2 = w (π σ a) / w (π σ u) := by
    rw [← action,← map_pow,square,map_div₀,weight,weight]

  obtain ⟨σ,rfl⟩ := full i
  obtain ⟨τ,h⟩ := full (π σ j)
  have ne : A (π σ u) j ≠ 0 := by
    intro eq
    have h' := ratio σ j
    rw [eq,zero_pow (by decide : 2 ≠ 0)] at h'
    exact div_ne_zero (nz _) (nz _) h'.symm
  have inv : A (π τ u) ((π τ).symm (π σ u)) ^ 2 = (A (π σ u) j ^ 2)⁻¹ := by
    rw [ratio,ratio,Equiv.apply_symm_apply,h,inv_div]
  have e : A (π σ u) j * A (π τ u) ((π τ).symm (π σ u)) ^ 2 = (A (π σ u) j)⁻¹ := by
    rw [inv,← inv_pow,sq,← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  exact ⟨ne,e ▸ (integral _ _).mul ((integral _ _).pow 2)⟩

end CatLib
