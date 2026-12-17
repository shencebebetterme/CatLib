/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:00:31 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.MonoidalFunctor

/-!
# Composition of tensor functors with coherent action comparisons

For `F : C ⥤ D`, `H : D ⥤ E`, the equivariant structure on `F ⋙ H` is
the composite of the two whiskered structures. This description makes
the monoidality of the composite formal.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {G C D E : Type*} [Group G] [Category* C] [Category* D] [Category* E]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D] [CategoricalGroupAction G E]
    (F : ModuleFunctor (Discrete G) C D) (H : ModuleFunctor (Discrete G) D E)

local notation "L" => F.toFunctor
local notation "K" => H.toFunctor

/-- The group comparison for the composite applies the comparison for `H`
followed by the image of the comparison for `F`. -/
theorem lineatorIso_comp (g : G) :
    (lineatorIso (F.comp H).toFunctor g).hom =
      (Functor.associator (L) (K) (act E g)).hom ≫
      Functor.whiskerLeft (L) (lineatorIso (K) g).hom ≫
      (Functor.associator (L) (act D g) (K)).inv ≫
      Functor.whiskerRight (lineatorIso (L) g).hom (K) ≫
      (Functor.associator (act C g) (L) (K)).hom := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  erw [Category.id_comp]
  rfl

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalGroupAction G C] [MonoidalGroupAction G D] [MonoidalGroupAction G E]
    [F.toFunctor.Monoidal] [H.toFunctor.Monoidal]

/-- Monoidality of the action comparisons is preserved by composition. -/
theorem lineatorIso_comp_monoidal (g : G)
    (hF : (lineatorIso (L) g).hom.IsMonoidal)
    (hH : (lineatorIso (K) g).hom.IsMonoidal) :
    letI : (F.comp H).toFunctor.Monoidal := inferInstanceAs ((L) ⋙ (K)).Monoidal
    (lineatorIso (F.comp H).toFunctor g).hom.IsMonoidal := by
  let : (F.comp H).toFunctor.Monoidal := inferInstanceAs ((L) ⋙ (K)).Monoidal
  rw [lineatorIso_comp]
  infer_instance

end CatLib.CategoricalGroupAction
