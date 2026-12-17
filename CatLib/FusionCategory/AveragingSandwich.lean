/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:10:28 +08:00
-/
module

public import CatLib.FusionCategory.MultiplicityRotation

/-! # Moving a tensor endomorphism past a rotated multiplicity basis

This is the pointwise equality of the two diagrams in the proof of
(8.75). The morphism on X ⊗ V is arbitrary and need not be invertible.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
namespace CatLib.Semisimple
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {X D Y E U V : C} [ExactPairing X D] [ExactPairing Y E] [ExactPairing D X] [ExactPairing E Y]

/-- Insert a projector on U ⊗ X* alongside an endomorphism of X ⊗ V, then close X. -/
def insertRight (X D : C) [ExactPairing X D] [ExactPairing D X]
    {U V : C} (p : U ⊗ D ⟶ U ⊗ D) (t : X ⊗ V ⟶ X ⊗ V) : U ⊗ V ⟶ U ⊗ V :=
  𝟙 (U ⊗ V) ⊗≫ (U ◁ η_ D X) ▷ V ⊗≫ (p ⊗ₘ t) ⊗≫ (U ◁ ε_ X D) ▷ V ⊗≫ 𝟙 (U ⊗ V)

/-- The term obtained by projecting Y ⊗ U to X, applying t on X ⊗ V, and
then including X again equals the rotated expression. -/
theorem rotate_insert (f : X ⟶ Y ⊗ U) (g : Y ⊗ U ⟶ X) (t : X ⊗ V ⟶ X ⊗ V) :
    FusionCenter.partialTraceLeft (η_ E Y) (ε_ Y E)
        ((α_ Y U V).inv ≫ g ▷ V ≫ t ≫ f ▷ V ≫ (α_ Y U V).hom) =
      insertRight X D (rotateOut k X D Y E U g ≫ rotateIn k X D Y E U f) t := by
  let F := (tensorLeftHomEquiv X Y E U).symm f
  let G := (tensorLeftHomEquiv U E Y X) g
  let i := rotateIn k X D Y E U f
  let p := rotateOut k X D Y E U g
  have hf : F = (tensorRightHomEquiv E X D U).symm i :=
    ((tensorRightHomEquiv E X D U).symm_apply_apply F).symm
  have hg : G = tensorRightHomEquiv U D X E p :=
    ((tensorRightHomEquiv U D X E).apply_symm_apply G).symm
  calc _ = G ▷ V ⊗≫ E ◁ t ⊗≫ F ▷ V := by
             dsimp only [FusionCenter.partialTraceLeft, F, G, tensorLeftHomEquiv, Equiv.symm, Equiv.coe_fn_mk]
             monoidal
       _ = 𝟙 (U ⊗ V) ⊗≫ (U ◁ η_ D X) ▷ V ⊗≫
           (p ▷ (X ⊗ V) ≫ E ◁ t ≫ i ▷ (X ⊗ V)) ⊗≫ (U ◁ ε_ X D) ▷ V ⊗≫ 𝟙 (U ⊗ V) := by
             rw [hf, hg]
             dsimp only [tensorRightHomEquiv, Equiv.symm, Equiv.coe_fn_mk]
             monoidal
       _ = _ := by
             change _ = insertRight X D (p ≫ i) t
             dsimp only [insertRight]
             rw [whisker_exchange i t, tensorHom_def, comp_whiskerRight]
             monoidal

end CatLib.Semisimple
