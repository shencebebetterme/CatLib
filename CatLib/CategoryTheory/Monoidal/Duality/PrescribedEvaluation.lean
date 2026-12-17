/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:23:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Normalizing cups for a prescribed cap

The mate of a nonzero cap between simple objects is invertible. This
makes it possible to retain a chosen basis of the evaluation channel
and adjust just one scalar in the coevaluation channel.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X Y : C} [HasRightDual X] [Simple (Xᘁ : C)] [Simple Y]

/-- When `Y` and `Xᘁ` are simple, a nonzero `v : Y ⊗ X ⟶ 𝟙_ C` extends to
a duality, via the isomorphism `Y ≅ Xᘁ` adjoint to `v`. -/
theorem exists_pairing_of_nonzero_cap {v : Y ⊗ X ⟶ 𝟙_ C} (hv : v ≠ 0) :
    ∃ p : ExactPairing X Y, p.evaluation' = v := by
  let E := tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C)
  let f := E v ≫ (λ_ (Xᘁ : C)).hom
  have hf : f ≠ 0 := by
    intro h
    have z : E v = 0 := by simpa [f] using congrArg (· ≫ (λ_ _).inv) h
    apply hv
    apply E.injective
    rw [z]
    simp [E, tensorRightHomEquiv]
  let := isIso_of_hom_simple hf
  refine ⟨exactPairingCongrRight (asIso f), ?_⟩
  change f ▷ X ≫ ε_ X (Xᘁ : C) = v
  apply E.injective
  exact (tensorRightHomEquiv_whiskerRight_comp_evaluation f).trans (by simp [f])

/-- If `dim End(X) = 1`, a chosen nonzero cup `u : 𝟙_ C ⟶ X ⊗ Y` and cap
`v : Y ⊗ X ⟶ 𝟙_ C` satisfy both triangles after replacing `u` by `c • u`. -/
theorem exists_normalized_pairing (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
    (dim : Module.finrank k (X ⟶ X) = 1)
    {u : 𝟙_ C ⟶ X ⊗ Y} {v : Y ⊗ X ⟶ 𝟙_ C} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ (c : k) (p : ExactPairing X Y), p.coevaluation' = c • u ∧ p.evaluation' = v := by
  obtain ⟨p, hp⟩ := exists_pairing_of_nonzero_cap hv
  let E := (Linear.homCongr k (λ_ X).symm (Iso.refl X)) ≪≫ₗ tensorRightHomLinearEquiv k _ X Y X
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (E.finrank_eq.symm.trans dim) hu p.coevaluation'
  exact ⟨c, p, hc.symm, hp⟩

end CatLib
