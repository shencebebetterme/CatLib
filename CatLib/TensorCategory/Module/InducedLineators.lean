/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:57:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleEquivalence

/-!
# Lineators specified by a comparison on generating functors

Suppose `F : M ⥤ X` and `G : M ⥤ Y` are module functors and `J(F(m)) ≅ G(m)`.
The comparison determines the lineator of `J` on `F(m)`. Generating
arrows between such objects are handled by a single naturality square.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C M X Y : Type*} [Category* C] [Category* M] [Category* X] [Category* Y] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C X] [MonoidalLeftAction C Y]
    (J : X ⥤ Y) (F : ModuleFunctor C M X) (G : ModuleFunctor C M Y)
    (i : ∀ m, J.obj (F.toFunctor.obj m) ≅ G.toFunctor.obj m)


/-- The unique component at `F(m)` that makes `i` compatible with the action. -/
def inducedLineator (A : C) (m : M) : A ⊙ₗ J.obj (F.toFunctor.obj m) ≅ J.obj (A ⊙ₗ F.toFunctor.obj m) :=
  (actionLeft Y A).mapIso (i m) ≪≫ μₗIso G.toFunctor A m ≪≫ (i (A ⊙ₗ m)).symm ≪≫
    (J.mapIso (μₗIso F.toFunctor A m)).symm

/-- The comparison square on a generating object. -/
@[reassoc] theorem inducedLineator_app (A : C) (m : M) :
    (inducedLineator J F G i A m).hom ≫ J.map (μₗ F.toFunctor A m) ≫ (i (A ⊙ₗ m)).hom =
      A ⊴ₗ (i m).hom ≫ μₗ G.toFunctor A m := by
  change (_ ≫ _ ≫ _ ≫ (J.mapIso (μₗIso F.toFunctor A m)).inv) ≫
    (J.mapIso (μₗIso F.toFunctor A m)).hom ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- To check naturality on a generator, it suffices to commute that
generator with the module actions before and after applying `J`. -/
theorem inducedLineator_naturality {F' : ModuleFunctor C M X} {G' : ModuleFunctor C M Y}
    (j : ∀ m, J.obj (F'.toFunctor.obj m) ≅ G'.toFunctor.obj m)
    {m n : M} (A : C) (u : F.toFunctor.obj m ⟶ F'.toFunctor.obj n)
    (v : G.toFunctor.obj m ⟶ G'.toFunctor.obj n)
    (u' : F.toFunctor.obj (A ⊙ₗ m) ⟶ F'.toFunctor.obj (A ⊙ₗ n))
    (v' : G.toFunctor.obj (A ⊙ₗ m) ⟶ G'.toFunctor.obj (A ⊙ₗ n))
    (q : J.map u ≫ (j n).hom = (i m).hom ≫ v)
    (q' : J.map u' ≫ (j (A ⊙ₗ n)).hom = (i (A ⊙ₗ m)).hom ≫ v')
    (s : A ⊴ₗ u ≫ μₗ F'.toFunctor A n = μₗ F.toFunctor A m ≫ u')
    (r : A ⊴ₗ v ≫ μₗ G'.toFunctor A n = μₗ G.toFunctor A m ≫ v') :
    A ⊴ₗ J.map u ≫ (inducedLineator J F' G' j A n).hom =
      (inducedLineator J F G i A m).hom ≫ J.map (A ⊴ₗ u) := by
  apply (cancel_mono (J.map (μₗ F'.toFunctor A n) ≫ (j (A ⊙ₗ n)).hom)).mp
  simp only [Category.assoc, inducedLineator_app]
  rw [← actionHomRight_comp_assoc, q, actionHomRight_comp, Category.assoc, r,
    ← J.map_comp_assoc, s, J.map_comp, Category.assoc, q', inducedLineator_app_assoc]

end CatLib.ModuleFunctor
