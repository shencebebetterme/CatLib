/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:25:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralTranslationComparison

/-!
# Functors preserving central translations

A comparison of the two translations is additional structure on a bimodule
category. The square saying that a bimodule functor respects it is invariant
under bimodule natural isomorphisms and stable under composition.
-/

@[expose] public section
namespace CatLib.CentralTranslationComparison
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D M N P : Type*} [Category* C] [Category* D] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
    [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal]
    (a : CentralTranslationComparison M F) (b : CentralTranslationComparison N F)

/-- The two paths `Z · T(m) ⟶ T(m · F(Z))` agree. -/
def PreservedBy (T : BimoduleFunctor C D M N) : Prop :=
  ∀ Z m, μₗ T.toFunctor Z.1 m ≫ T.toFunctor.map (a.iso Z m).hom =
    (b.iso Z (T.toFunctor.obj m)).hom ≫ μₗ T.toFunctor (F.obj Z).1 m

theorem preservedBy_id : a.PreservedBy a (BimoduleFunctor.id C D M) := by
  intro Z m
  change 𝟙 _ ≫ (a.iso Z m).hom = (a.iso Z m).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The lifted comparison is preserved by the original functor. -/
theorem pull_preservedBy (T : BimoduleFunctor C D M N) (ff : T.toFunctor.FullyFaithful) :
    (b.pull T ff).PreservedBy b T := b.pullIso_map T ff

variable {a b} {c : CentralTranslationComparison P F} {T T' : BimoduleFunctor C D M N}
    {U : BimoduleFunctor C D N P}

/-- A composite of functors preserving translations preserves translations. -/
theorem PreservedBy.comp (h : a.PreservedBy b T) (j : b.PreservedBy c U) :
    a.PreservedBy c (T.comp U) := by
  intro Z m
  change (μₗ U.toFunctor Z.1 _ ≫ U.toFunctor.map (μₗ T.toFunctor Z.1 m)) ≫
      U.toFunctor.map (T.toFunctor.map (a.iso Z m).hom) =
    (c.iso Z _).hom ≫ μₗ U.toFunctor (F.obj Z).1 _ ≫ U.toFunctor.map (μₗ T.toFunctor (F.obj Z).1 m)
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc, j, Category.assoc]

/-- The comparison square is independent of the representative of `[T]`. -/
theorem PreservedBy.of_iso (h : a.PreservedBy b T) (i : T ≅ T') :
    a.PreservedBy b T' := by
  intro Z m
  let t := BimoduleFunctor.forget.mapIso i
  apply (cancel_epi (Z.1 ⊴ₗ (t.hom.app m))).mp
  change Z.1 ⊴ₗ i.hom.hom.app m ≫ _ = Z.1 ⊴ₗ i.hom.hom.app m ≫ _
  rw [← reassoc_of% (i.hom.left Z.1 m), ← i.hom.hom.naturality,
    ← Category.assoc, h, Category.assoc, i.hom.right, b.naturality_assoc]

/-- Faithfulness of `T` detects equality of translation comparisons. -/
theorem PreservedBy.unique [T.toFunctor.Faithful] (h : a.PreservedBy b T)
    {a' : CentralTranslationComparison M F} (j : a'.PreservedBy b T) (Z : Center C) (m : M) :
    (a.iso Z m).hom = (a'.iso Z m).hom := by
  apply T.toFunctor.map_injective
  exact (cancel_epi (μₗ T.toFunctor Z.1 m)).mp ((h Z m).trans (j Z m).symm)

end CatLib.CentralTranslationComparison
