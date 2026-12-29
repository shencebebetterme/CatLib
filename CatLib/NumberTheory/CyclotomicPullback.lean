/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:03:47 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicFieldCharacters
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter
public import CatLib.NumberTheory.QuadraticCharacterConductor

/-! # Compatibility of cyclotomic restrictions

Two congruence levels supporting the same Galois action yield the same
primitive Dirichlet data. This allows the ordinary center and the center
of the sphericalization to be used with a common conductor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open DirichletCharacter
variable {K : IntermediateField ℚ ℂ} {N M : ℕ} [NeZero N] [NeZero M]

/-- Two unit-group restrictions agree at a common level. -/
theorem cyclotomic_pullback_eq (π : (ZMod N)ˣ →* (K ≃ₐ[ℚ] K))
    (φ : (ZMod M)ˣ →* (K ≃ₐ[ℚ] K))
    (hπ : ∀ (u : (ZMod N)ˣ) (σ : ℂ ≃ₐ[ℚ] ℂ),
      σ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
      ∀ x : K, (π u x : ℂ) = σ x)
    (hφ : ∀ (u : (ZMod M)ˣ) (σ : ℂ ≃ₐ[ℚ] ℂ),
      σ (ZMod.stdAddChar (1:ZMod M)) = ZMod.stdAddChar (1:ZMod M)^(u:ZMod M).val →
      ∀ x : K, (φ u x : ℂ) = σ x)
    (η : (K ≃ₐ[ℚ] K) →* ℂˣ) :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    let ψ : DirichletCharacter ℂ M := MulChar.ofUnitHom (η.comp φ)
    χ.conductor = ψ.conductor ∧ χ.primitiveCharacter 2 = ψ.primitiveCharacter 2 := by
  intro χ ψ
  let d := dvd_mul_right N M
  let e := dvd_mul_left M N
  have same (u : (ZMod (N*M))ˣ) : π (ZMod.unitsMap d u) = φ (ZMod.unitsMap e u) := by
    obtain ⟨σ, pow⟩ := CyclotomicProjection.power_automorphism (NeZero.pos (N*M))
      (ZMod.val_coe_unit_coprime u).symm
    have root := (pow _ (stdAddChar_one_primitive (N*M)).pow_eq_one).trans (stdAddChar_pow_val _)
    have uN := (QuadraticCharacter.restrict_root_action d root).trans (stdAddChar_pow_val _).symm
    have uM := (QuadraticCharacter.restrict_root_action e root).trans (stdAddChar_pow_val _).symm
    ext x
    exact (hπ _ σ uN x).trans (hφ _ σ uM x).symm
  have eq : changeLevel d χ = changeLevel e ψ := by
    apply MulChar.ext
    intro u
    simp only [χ, ψ, changeLevel_def, MulChar.ofUnitHom_coe, MulChar.coe_toUnitHom,
      MonoidHom.comp_apply, same]
  constructor
  · rw [← χ.conductor_changeLevel d, eq, conductor_changeLevel]
  · have h := (primitiveCharacter_changeLevel_apply d χ 2).symm
    rw [eq, primitiveCharacter_changeLevel_apply] at h
    simpa only [Int.cast_ofNat] using h

end CatLib
