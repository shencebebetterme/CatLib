/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-30 09:18:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InversePairing
public import CatLib.TensorCategory.Center.Dual

/-! # Tensor invertibility in the Drinfeld center -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory ExactPairing
set_option backward.isDefEq.respectTransparency false

/-- Tensor invertibility of a central object can be checked in the base. -/
theorem FusionCenter.invertible_iff {C : Type*} [Category* C] [MonoidalCategory C]
    (X : Center C) : IsTensorInvertible X ↔ IsTensorInvertible X.1 := by
  refine ⟨fun t => t.map (Center.forget C),fun t => ?_⟩
  obtain ⟨Y,p,e,d⟩ := t.exists_exactPairing
  have i (U : C) : IsIso (rotate X.1 Y (X.2.β U).inv) := by
    rw [rotate_eq_comp]
    infer_instance
  let Z : Center C := ⟨Y, {
    β := fun U => asIso (rotate X.1 Y (X.2.β U).inv)
    monoidal := X.2.rotate_inv_monoidal Y
    naturality := X.2.rotate_inv_naturality Y }⟩
  let cap : Z ⊗ X ⟶ 𝟙_ (Center C) := ⟨ε_ X.1 Y, X.2.evaluation_comm Y⟩
  have : IsIso cap.f := e
  exact ⟨Z,⟨β_ _ _ ≪≫ Center.isoMk cap⟩,⟨Center.isoMk cap⟩⟩

end CatLib
