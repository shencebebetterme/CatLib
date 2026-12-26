/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The reversed tensor product of a semistrict monoidal 2-category, and bending on the left.
-/
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.TwoCategory.Gray.Spherical.Properties
public import CatLib.TwoCategory.Gray.FoldEquivalence

@[expose] public section
/-!
# Bending a 1-morphism with a fold on the left

With the reversed tensor product `A ⊠' X = X ⊠ A` a semistrict monoidal 2-category is again one,
the left tensor products becoming the right ones and the interchangers being inverted.  So a
statement on bending to the right has a mirror image on bending to the left.  In a pivotal
2-category the folds of a dual object then give two equivalences: `f ↦ e_{X#} ∘ (f ⊠ X)` on the
1-morphisms into `X#`, and `f ↦ e_{X#} ∘ (X# ⊠ f)` on those into `X`.

## Main results

* `CategoryTheory.Bicategory.TensorActions.reverse`: the reversed tensor product.
* `CategoryTheory.Bicategory.TensorActions.Pivotal.isEquivalence_bendDual`,
  `Pivotal.isEquivalence_bendLeft`: the two equivalences.
-/

namespace CategoryTheory.Bicategory.TensorActions

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

variable {M : TensorActions B}

/-- Bending on the left with 1-morphisms `e` and `i` whose snakes are isomorphic to identities
is an equivalence of categories. -/
theorem isEquivalence_tensorLeft_comp_postcomp {A X D : B}
    (e : M.tensorObj D X ⟶ M.tensorUnit) (i : M.tensorUnit ⟶ M.tensorObj X D)
    (c : eqToHom (M.tensorObj_unit_left X).symm ≫ (M.tensorRight X).obj i ≫
      eqToHom (M.tensorObj_assoc X D X) ≫ (M.tensorLeft X).obj e ≫
      eqToHom (M.tensorObj_unit_right X) ≅ 𝟙 X)
    (d : 𝟙 D ≅ eqToHom (M.tensorObj_unit_right D).symm ≫ (M.tensorLeft D).obj i ≫
      eqToHom (M.tensorObj_assoc D X D).symm ≫ (M.tensorRight D).obj e ≫
      eqToHom (M.tensorObj_unit_left D)) :
    (M.tensorLeft D ⋙ postcomp _ e :
      (A ⟶ X) ⥤ (M.tensorObj D A ⟶ M.tensorUnit)).IsEquivalence :=
  M.reverse.isEquivalence_tensorRight_comp_postcomp e i c d

namespace Pivotal

variable {P : M.PlanarPivotal} (S : Pivotal P)

/-- Bending with the fold of a dual object on the right is an equivalence. -/
theorem isEquivalence_bendDual (A X : B) :
    (M.tensorRight X ⋙ postcomp _ (S.evDual X) :
      (A ⟶ S.dualObj X) ⥤ (M.tensorObj A X ⟶ M.tensorUnit)).IsEquivalence := by
  have key : ∀ (D : B) (hD : D = S.dualObj (S.dualObj X)),
      (M.tensorRight D ⋙ postcomp _
        (eqToHom (congrArg (M.tensorObj (S.dualObj X)) hD) ≫ S.ev (S.dualObj X)) :
          (A ⟶ S.dualObj X) ⥤ (M.tensorObj A D ⟶ M.tensorUnit)).IsEquivalence := by
    intro D hD
    subst hD
    rw [eqToHom_refl, Bicategory.Strict.id_comp]
    exact S.isEquivalence_bend M A (S.dualObj X)
  exact key X (S.dualObj_dualObj X).symm

/-- Bending with the fold of a dual object on the left is an equivalence. -/
theorem isEquivalence_bendLeft (A X : B) :
    (M.tensorLeft (S.dualObj X) ⋙ postcomp _ (S.evDual X) :
      (A ⟶ X) ⥤ (M.tensorObj (S.dualObj X) A ⟶ M.tensorUnit)).IsEquivalence := by
  have key : ∀ (Y : B) (hY : Y = S.dualObj (S.dualObj X)),
      (M.tensorLeft (S.dualObj X) ⋙ postcomp _
        (eqToHom (congrArg (M.tensorObj (S.dualObj X)) hY) ≫ S.ev (S.dualObj X)) :
          (A ⟶ Y) ⥤ (M.tensorObj (S.dualObj X) A ⟶ M.tensorUnit)).IsEquivalence := by
    intro Y hY
    subst hY
    rw [eqToHom_refl, Bicategory.Strict.id_comp]
    exact isEquivalence_tensorLeft_comp_postcomp (S.ev _) (S.coev _) (S.cuspD _).symm
      (S.cuspC _).symm
  exact key X (S.dualObj_dualObj X).symm

end Pivotal

end CategoryTheory.Bicategory.TensorActions
