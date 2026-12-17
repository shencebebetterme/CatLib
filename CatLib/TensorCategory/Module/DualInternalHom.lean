/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:51:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.TensorCategory.Module.InternalHomDuality

/-!
# Duals of module internal Homs (EGNO 7.12.28)

If `K = [Z,X]`, its left dual in Mathlib's convention corepresents
`F ↦ Hom(Z, F ⊙ₗ X)`. Conversely, the right dual of a corepresenting object
represents the internal Hom. The two Hom types may live in different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {D M : Type*} [Category* D] [MonoidalCategory D] [Category* M] [MonoidalLeftAction D M]
variable {Z X : M}

section Forward

variable {K : D} [HasLeftDual K] (h : ModuleInternalHom D Z X K)

/-- Move the acting object across the Hom, first in `D` and then in `M`. -/
def dualHomEquiv (F : D) [HasRightDual F] : ((ᘁK : D) ⟶ F) ≃ (Z ⟶ F ⊙ₗ X) :=
  (rightAdjointMateEquiv (ᘁK) F).trans <| h.homEquiv.trans <|
    (actionDualAdjunction M F (Fᘁ)).homEquiv Z X

/-- Naturality of the corepresenting bijection in the acting object. -/
theorem dualHomEquiv_naturality {F F' : D} [HasRightDual F] [HasRightDual F']
    (f : F ⟶ F') (g : (ᘁK : D) ⟶ F) :
    h.dualHomEquiv F' (g ≫ f) = h.dualHomEquiv F g ≫ f ⊵ₗ X := by
  change ((actionDualAdjunction M F' (F'ᘁ)).homEquiv Z X)
    (h.homEquiv (rightAdjointMateEquiv (ᘁK) F' (g ≫ f))) = _
  rw [rightAdjointMateEquiv_apply, comp_rightAdjointMate, h.homEquiv_comp]
  change _ = ((actionDualAdjunction M F (Fᘁ)).homEquiv Z X)
    (h.homEquiv (rightAdjointMateEquiv (ᘁK) F g)) ≫ f ⊵ₗ X
  rw [rightAdjointMateEquiv_apply]
  exact actionDualAdjunction_naturality M f (h.homEquiv (gᘁ))

/-- Naturality of the inverse bijection. -/
theorem dualHomEquiv_symm_naturality {F F' : D} [HasRightDual F] [HasRightDual F']
    (f : F ⟶ F') (g : Z ⟶ F ⊙ₗ X) :
    (h.dualHomEquiv F').symm (g ≫ f ⊵ₗ X) = (h.dualHomEquiv F).symm g ≫ f := by
  apply (h.dualHomEquiv F').injective
  rw [Equiv.apply_symm_apply, h.dualHomEquiv_naturality, Equiv.apply_symm_apply]

/-- The dual internal Hom corepresents morphisms into the action. -/
def dualCorepresentableBy [RightRigidCategory D] :
    (actionRight D X ⋙ coyoneda.obj (Opposite.op Z)).CorepresentableBy (ᘁK : D) where
  homEquiv {F} := h.dualHomEquiv F
  homEquiv_comp f g := h.dualHomEquiv_naturality f g

end Forward

section Converse

variable {R : D} [HasRightDual R]
variable (h : (actionRight D X ⋙ coyoneda.obj (Opposite.op Z)).CorepresentableBy R)

/-- First construct the representing bijections on right duals. -/
def onRightDual (F : D) [HasRightDual F] :
    ((Fᘁ : D) ⟶ (Rᘁ : D)) ≃ (Fᘁ ⊙ₗ Z ⟶ X) :=
  (rightAdjointMateEquiv R F).symm.trans <| h.homEquiv.trans <|
    ((actionDualAdjunction M F (Fᘁ)).homEquiv Z X).symm

private theorem onRightDual_naturality {F F' : D} [HasRightDual F] [HasRightDual F']
    (f : F ⟶ F') (g : (Fᘁ : D) ⟶ (Rᘁ : D)) :
    onRightDual h F' (fᘁ ≫ g) = (fᘁ) ⊵ₗ Z ≫ onRightDual h F g := by
  obtain ⟨a, rfl⟩ := (rightAdjointMateEquiv R F).surjective g
  have mate : fᘁ ≫ rightAdjointMateEquiv R F a = rightAdjointMateEquiv R F' (a ≫ f) := by
    rw [rightAdjointMateEquiv_apply, rightAdjointMateEquiv_apply, comp_rightAdjointMate]
  rw [mate]
  apply ((actionDualAdjunction M F' (F'ᘁ)).homEquiv Z X).injective
  rw [actionDualAdjunction_naturality]
  simp only [onRightDual, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (((actionDualAdjunction M F' (F'ᘁ)).homEquiv Z X).apply_symm_apply
    (h.homEquiv (a ≫ f))).trans <| (h.homEquiv_comp f a).trans <|
      congrArg (fun g : Z ⟶ F ⊙ₗ X => g ≫ f ⊵ₗ X)
        (((actionDualAdjunction M F (Fᘁ)).homEquiv Z X).apply_symm_apply (h.homEquiv a)).symm

/-- If `R` corepresents `F ↦ Hom(Z,F ⊙ₗ X)`, its right dual is an internal Hom
`[Z,X]`. Every object is the right dual of its left dual, and every morphism
is a right adjoint mate between those objects. -/
def ofCorepresentableBy [LeftRigidCategory D] : ModuleInternalHom D Z X (Rᘁ) where
  homEquiv {F} := onRightDual h (ᘁF)
  homEquiv_comp {F F'} f g := by
    obtain ⟨a, ha⟩ := (rightAdjointMateEquiv (ᘁF') (ᘁF)).surjective f
    rw [rightAdjointMateEquiv_apply] at ha
    subst f
    exact onRightDual_naturality h a g

end Converse

end CatLib.ModuleInternalHom
