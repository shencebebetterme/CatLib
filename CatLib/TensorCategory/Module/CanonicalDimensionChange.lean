/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:57:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularModuleHom
public import CatLib.TensorCategory.Module.FrobeniusRegular
public import CatLib.TensorCategory.Module.CanonicalAlgebraTrace

/-! # Changing the Frobenius isomorphism of a connected algebra

The endomorphism in EGNO 7.21.17 makes sense before identifying any unit
endomorphism with a scalar. For a connected algebra, all right-regular
self-dualities differ by a unit of the ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory Limits MonoidalCategory MonObj FrobeniusPairing FusionCenter
set_option backward.isDefEq.respectTransparency false

section Algebra
variable {E : Type*} [Category* E] [MonoidalCategory E] (A : E) [MonObj A] [HasRightDual A]
  (φ : RightModules.dualRegular A ≅ RightModules.regular A)

/-- Definition 7.21.17, with codomain the endomorphisms of the unit as in the errata. -/
def dimensionEnd : 𝟙_ E ⟶ 𝟙_ E :=
  letI := ofRegularIso A φ
  η[A] ≫ ComonObj.comul (X := A) ≫ μ[A] ≫ ComonObj.counit (X := A)

end Algebra

section Trace
variable {E : Type*} [Category* E] [MonoidalCategory E] [RightRigidCategory E]
  (A : E) [MonObj A] (φ : RightModules.dualRegular A ≅ RightModules.regular A)
attribute [local instance 2000] RightRigidCategory.rightDual

/-- Closing the Frobenius coproduct followed by the product computes the
quantum trace of the comparison with the double dual. -/
theorem dimensionEnd_eq_trace :
    dimensionEnd A φ = (leftQuantumTrace (selfDualLift (regularIso A φ).symm).hom).asHom := by
  let p := regularPairing A φ
  have cap := regularPairing_eval A φ
  change p.evaluation' = μ[A] ≫ regularCounit A φ at cap
  have cup := @unit_comul E _ _ A _ p
  change η[A] ≫ @comul E _ _ A _ p ≫ μ[A] ≫ regularCounit A φ = _
  rw [← cap, ← Category.assoc, cup]
  change (η_ A (Aᘁ) ≫ A ◁ (regularIso A φ).hom) ≫
      (regularIso A φ).inv ▷ A ≫ ε_ A (Aᘁ) = η_ A (Aᘁ) ≫
      ((regularIso A φ).inv ≫ ((regularIso A φ).hom)ᘁ) ▷ (Aᘁ : E) ≫ ε_ (Aᘁ) ((Aᘁ)ᘁ)
  rw [comp_whiskerRight, Category.assoc, Category.assoc, rightAdjointMate_comp_evaluation,
    whisker_exchange_assoc]

end Trace

section Change
variable (k : Type*) [Field k] {E : Type*} [Category* E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] (A : E)
  [MonObj A] [HasRightDual A] (φ ψ : RightModules.dualRegular A ≅ RightModules.regular A)

/-- Under connectedness the two forms differ by a nonzero scalar, already
as morphisms of right modules. -/
theorem change_of_form (connected : Module.finrank k (𝟙_ E ⟶ A) = 1) :
    ∃ t : kˣ, ψ.hom = (t : k) • φ.hom := by
  let B := RightModules.regular A
  have dim := ((Linear.homCongr k φ.symm (Iso.refl B)).symm.finrank_eq.trans
    ((RightModules.regularEndLinearEquiv k A).finrank_eq.trans connected))
  let := Module.nontrivial_of_finrank_pos (by rw [dim]; decide)
  have nz (e : RightModules.dualRegular A ≅ B) : e.hom ≠ 0 := by
    obtain ⟨f,hf⟩ := exists_ne (0 : RightModules.dualRegular A ⟶ B)
    intro hz
    exact hf (by rw [← Category.id_comp f, ← e.hom_inv_id, hz, zero_comp, zero_comp])
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one dim (nz φ) ψ.hom
  exact ⟨Units.mk0 t (fun hz => nz ψ (by simpa [hz] using ht.symm)), ht.symm⟩

/-- Equations (7.67) and (7.68) scale the coproduct and counit by opposite powers. -/
theorem change_comul_counit (t : kˣ) (h : ψ.hom = (t : k) • φ.hom) :
    (ofRegularIso A ψ).comul = (t : k) • (ofRegularIso A φ).comul ∧
    (ofRegularIso A ψ).counit = ((t⁻¹ : kˣ) : k) • (ofRegularIso A φ).counit := by
  have hh : (regularIso A ψ).hom = (t : k) • (regularIso A φ).hom :=
    congrArg Monad.Algebra.Hom.f h
  have hi : (regularIso A ψ).inv = ((t⁻¹ : kˣ) : k) • (regularIso A φ).inv := by
    apply (cancel_epi (regularIso A ψ).hom).mp
    rw [Iso.hom_inv_id, hh, Linear.comp_smul, Linear.smul_comp, Iso.hom_inv_id, smul_smul]
    simp
  constructor
  · rw [ofRegularIso_comul, ofRegularIso_comul, hh, hi, tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    simp [tensorHom_def]
  · rw [ofRegularIso_counit, ofRegularIso_counit, hi, Linear.smul_comp]

/-- Proposition 7.21.16, valid for every connected algebra with a regular self-duality. -/
theorem dimensionEnd_independent (connected : Module.finrank k (𝟙_ E ⟶ A) = 1) :
    dimensionEnd A ψ = dimensionEnd A φ := by
  obtain ⟨t, ht⟩ := change_of_form k A φ ψ connected
  obtain ⟨hc, he⟩ := change_comul_counit k A φ ψ t ht
  simp only [dimensionEnd, hc, he, Linear.smul_comp, Linear.comp_smul, smul_smul]
  simp

end Change
end CatLib.CanonicalAlgebra
