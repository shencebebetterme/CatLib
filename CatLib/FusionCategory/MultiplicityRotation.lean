/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:06:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.TensorCategory.Pivotal.PartialTrace

/-! # Rotating a pair of multiplicity spaces

For (8.75), rotate an inclusion using the ordinary adjunctions, and rotate
a projection using the opposite pairings. Closing the resulting pair of
maps gives the same scalar before and after rotation by interchange of the
two partial traces. No pivotal structure or braiding is used.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open CatLib.FusionCenter
namespace CatLib.Semisimple
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable (X D Y E U : C) [ExactPairing X D] [ExactPairing Y E]

/-- Rotate an inclusion X → Y ⊗ U into an inclusion Y* → U ⊗ X*. -/
def rotateIn : (X ⟶ Y ⊗ U) ≃ₗ[k] (E ⟶ U ⊗ D) :=
  (tensorLeftHomLinearEquiv k X Y E U).symm.trans (tensorRightHomLinearEquiv k E X D U)

variable [ExactPairing D X] [ExactPairing E Y]

/-- Rotate a projection in the reverse direction using the opposite pairings. -/
def rotateOut : (Y ⊗ U ⟶ X) ≃ₗ[k] (U ⊗ D ⟶ E) :=
  (tensorLeftHomLinearEquiv k U E Y X).trans (tensorRightHomLinearEquiv k U D X E).symm

/-- Closing a rotated inclusion against a rotated projection equals the original trace.
Taking the dimension of the simple on each side gives the factor d⁺(X)/d⁺(Y). -/
theorem rotate_trace (f : X ⟶ Y ⊗ U) (g : Y ⊗ U ⟶ X) :
    η_ Y E ≫ Y ◁ (rotateIn k X D Y E U f ≫ rotateOut k X D Y E U g) ≫ ε_ E Y =
    η_ X D ≫ (f ≫ g) ▷ D ≫ ε_ D X := by
  let F := (tensorLeftHomEquiv X Y E U).symm f
  let G := (tensorLeftHomEquiv U E Y X) g
  have r : rotateIn k X D Y E U f ≫ rotateOut k X D Y E U g =
      partialTraceRight (η_ X D) (ε_ D X) (F ≫ G) := by
    change tensorRightHomEquiv E X D U F ≫ (tensorRightHomEquiv U D X E).symm G = _
    dsimp only [tensorRightHomEquiv, Equiv.symm, Equiv.coe_fn_mk, partialTraceRight]
    monoidal
  have l : f ≫ g = partialTraceLeft (η_ Y E) (ε_ E Y) (F ≫ G) := by
    calc f ≫ g = tensorLeftHomEquiv X Y E U F ≫ (tensorLeftHomEquiv U E Y X).symm G := by
           simp only [F, G, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
         _ = _ := by
           dsimp only [tensorLeftHomEquiv, Equiv.symm, Equiv.coe_fn_mk, partialTraceLeft]
           monoidal
  rw [r, l]
  exact partialTrace_interchange _ _ _ _ _

end CatLib.Semisimple
