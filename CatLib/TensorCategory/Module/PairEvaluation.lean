/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:22:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimultaneousAction
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal

/-! # Coherence for evaluation after translation (EGNO 7.16.1)

To multiply two pairs, move the outer translating object through the
inner endofunctor, then reassociate. The key identity below combines
the lineator axiom with the pentagon for the original module action.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace PairEvaluation
variable {C M : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [MonoidalLeftAction C M]
    {X X' Y Y' : C} {m n : M}

/-- The internal part of the tensorator for (X,F) and (Y,G). -/
def join (X Y : C) (G : ModuleFunctor C M M) (m : M) :
    X ⊙ₗ G.toFunctor.obj (Y ⊙ₗ m) ⟶ G.toFunctor.obj ((X ⊗ Y) ⊙ₗ m) :=
  μₗ G.toFunctor X (Y ⊙ₗ m) ≫ G.toFunctor.map (αₗ X Y m).inv

theorem join_natural {G H : ModuleFunctor C M M} (f : X ⟶ X') (g : Y ⟶ Y')
    (a : G ⟶ H) (t : m ⟶ n) :
    (f ⊙ₗₘ (G.toFunctor.map (g ⊙ₗₘ t) ≫ a.hom.app (Y' ⊙ₗ n))) ≫ join X' Y' H n =
      join X Y G m ≫ G.toFunctor.map ((f ⊗ₘ g) ⊙ₗₘ t) ≫ a.hom.app ((X' ⊗ Y') ⊙ₗ n) := by
  rw [actionHom_def, actionHomRight_comp, join, join]
  simp only [Category.assoc]
  rw [← Category.assoc (X' ⊴ₗ a.hom.app (Y' ⊙ₗ n)), ← a.comm, Category.assoc (μₗ G.toFunctor _ _), μₗ_naturality_right_assoc, μₗ_naturality_left_assoc,
    ← a.hom.naturality, ← G.toFunctor.map_comp_assoc, ← G.toFunctor.map_comp_assoc,
    ← G.toFunctor.map_comp_assoc, ← actionHom_def, ← actionAssocIso_inv_naturality]

theorem join_assoc (X Y Z : C) (H : ModuleFunctor C M M) (m : M) :
    (αₗ X Y (H.toFunctor.obj (Z ⊙ₗ m))).inv ≫ join (X ⊗ Y) Z H m ≫
      H.toFunctor.map ((α_ X Y Z).hom ⊵ₗ m) =
    X ⊴ₗ join Y Z H m ≫ join X (Y ⊗ Z) H m := by
  have pentagon :
      (αₗ X Y (Z ⊙ₗ m)).inv ≫ (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m =
        X ⊴ₗ (αₗ Y Z m).inv ≫ (αₗ X (Y ⊗ Z) m).inv := by
    apply (cancel_mono ((αₗ X (Y ⊗ Z) m).hom ≫ X ⊴ₗ (αₗ Y Z m).hom)).mp
    simp only [Category.assoc, associator_actionHom, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      ← actionHomRight_comp, actionHomRight_id]
  unfold join
  rw [← Category.assoc, ← Category.assoc, ← μₗ_associativity_inv, actionHomRight_comp]
  simp only [Category.assoc]
  rw [μₗ_naturality_right_assoc, ← H.toFunctor.map_comp, ← H.toFunctor.map_comp,
    ← H.toFunctor.map_comp, pentagon]

end PairEvaluation
end CatLib.DualModuleCategory
