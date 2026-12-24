/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:40:54 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import CatLib.NumberTheory.DNumberIdeal

/-! # The d-number condition over a characteristic-zero field

An algebraic number generating a Galois-stable ideal of algebraic integers
in the complex numbers generates a stable ideal after any embedding of the
algebraic numbers in a characteristic-zero field.
-/

@[expose] public section
noncomputable section
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {L : Type*} [Field L] [CharZero L]

/-- Ostrik's principal-ideal condition, using the algebraic integers in
the coefficient field. For `L = ℂ` this is definitionally `IsDNumber`. -/
def IsDNumberIn (z : L) : Prop :=
  ∃ hz : IsIntegral ℤ z, ∀ σ : L ≃ₐ[ℚ] L,
    Ideal.span ({⟨z,hz⟩} : Set (integralClosure ℤ L)) =
    Ideal.span ({⟨σ z, hz.map σ.toRingEquiv.toRingHom.toIntAlgHom⟩} : Set (integralClosure ℤ L))

theorem isDNumberIn_complex {z : ℂ} : IsDNumberIn z ↔ IsDNumber z := Iff.rfl

theorem isDNumberIn_of_integral_ratios {z : L} (hz : IsIntegral ℤ z)
    (ratios : ∀ σ : L ≃ₐ[ℚ] L, IsIntegral ℤ (z / σ z)) : IsDNumberIn z := by
  refine ⟨hz, fun σ => ?_⟩
  by_cases h : z = 0
  · subst z
    simp only [map_zero]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨⟨_, ratios σ⟩, Subtype.ext (mul_div_cancel₀ z ((map_ne_zero σ).mpr h)).symm⟩
  rw [Ideal.span_singleton_le_span_singleton]
  have r := (ratios σ.symm).map σ.toRingEquiv.toRingHom.toIntAlgHom
  change IsIntegral ℤ (σ (z / σ.symm z)) at r
  rw [map_div₀, AlgEquiv.apply_symm_apply] at r
  exact ⟨⟨_, r⟩, Subtype.ext (mul_div_cancel₀ (σ z) h).symm⟩

/-- Restrict an automorphism along the coefficient embedding and extend it
to the complex numbers to transport integrality of Galois quotients. -/
theorem IsDNumber.map_algebraicNumbers {a : algebraicClosure ℚ ℂ} (ha : IsDNumber (a : ℂ))
    (f : algebraicClosure ℚ ℂ →+* L) : IsDNumberIn (f a) := by
  let K := algebraicClosure ℚ ℂ
  have lift (x : K) (h : IsIntegral ℤ (x : ℂ)) : IsIntegral ℤ (f x) :=
    ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom K.val.injective).mp h).map f.toIntAlgHom
  apply isDNumberIn_of_integral_ratios (lift a ha.choose)
  intro σ
  let : Algebra K L := f.toAlgebra
  let τ := σ.restrictNormal K
  obtain ⟨γ,hγ⟩ := extend_algebraicNumbers_aut τ.toRingEquiv
  have r := (isDNumber_iff_integral_ratios ha.choose).mp ha γ.toRatAlgEquiv
  change IsIntegral ℤ ((a : ℂ) / γ a) at r
  rw [hγ] at r
  change IsIntegral ℤ ((a : ℂ) / (τ a : ℂ)) at r
  have h := lift (a / τ a) (by simpa using r)
  have e : f (τ a) = σ (f a) := σ.restrictNormal_commutes K a
  rwa [map_div₀, e] at h

end CatLib
