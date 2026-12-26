/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:47:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReflectTransformation
public import CatLib.TensorCategory.Equivariantization.TensorComparisons
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Inverting monoidal action comparisons

The comparison on the inverse equivalence is the mate of the inverse
comparison on the original functor. Postcomposing with the original
functor exhibits it as a composite of monoidal transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    (E : ModuleEquivalence (Discrete G) C D)
local notation "L" => E.toFunctor
local notation "H" => E.inverse.toFunctor
local notation "e" => E.toFunctor.asEquivalence

namespace CategoricalGroupAction

/-- The counit formula for the lineator on the inverse, as a natural
transformation rather than a component equation. -/
theorem whiskerRight_inverse_lineator (g : G) :
    Functor.whiskerRight (lineatorIso (H) g).hom (L) =
      (Functor.associator (H) (act C g) (L)).hom ≫
      Functor.whiskerLeft (H) (lineatorIso (L) g).inv ≫
      (Functor.associator (H) (L) (act D g)).inv ≫
      Functor.whiskerRight (e).counitIso.hom (act D g) ≫
      (Functor.leftUnitor (act D g)).hom ≫ (Functor.rightUnitor (act D g)).inv ≫
      Functor.whiskerLeft (act D g) (e).counitIso.inv ≫
      (Functor.associator (act D g) (H) (L)).inv := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.id_comp]
  apply (cancel_mono ((e).counitIso.hom.app ((act D g).obj X))).mp
  simp only [Category.assoc]
  erw [Category.id_comp, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
  exact ModuleAdjunction.lineator_counit (F := E.toFunctor) (C := Discrete G)
    (e).toAdjunction (Discrete.mk g) X

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalGroupAction G C]
  [MonoidalGroupAction G D] [E.toFunctor.Monoidal]

local instance : (e).functor.Monoidal := inferInstanceAs (L).Monoidal

theorem inverse_lineator_monoidal (g : G) (h : (lineatorIso (L) g).hom.IsMonoidal) :
    letI : (H).Monoidal := (e).inverseMonoidal
    (lineatorIso (H) g).hom.IsMonoidal := by
  let : (H).Monoidal := (e).inverseMonoidal
  let : (e).inverse.Monoidal := (e).inverseMonoidal
  let : (e).counitIso.hom.IsMonoidal := inferInstanceAs (e).counit.IsMonoidal
  have : (Functor.whiskerRight (lineatorIso (H) g).hom (L)).IsMonoidal := by
    rw [whiskerRight_inverse_lineator]
    infer_instance
  exact isMonoidal_of_whiskerRight (L) _

end CategoricalGroupAction

namespace EquivariantObject

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalGroupAction G C]
  [MonoidalGroupAction G D] [E.toFunctor.Monoidal]

local instance : (e).functor.Monoidal := inferInstanceAs (L).Monoidal
local notation "J" => E.toModuleFunctor
local notation "K" => E.inverse.toModuleFunctor
local notation "U" => ModuleFunctor.id (Discrete G) D

/-- The counit on equivariant objects is monoidal for the tensorators
obtained directly from the equivalence and its inverse. -/
theorem mapEquivalence_counit_monoidal (line : ∀ g : G, (lineatorIso (L) g).hom.IsMonoidal) :
    letI : (H).Monoidal := (e).inverseMonoidal
    letI : (mapEquivalence E).functor.Monoidal := mapFunctorMonoidal (J) line
    letI : (mapEquivalence E).inverse.Monoidal :=
      mapFunctorMonoidal (K) (fun g => inverse_lineator_monoidal E g (line g))
    (mapEquivalence E).counitIso.hom.IsMonoidal := by
  let : (H).Monoidal := (e).inverseMonoidal
  let : (e).inverse.Monoidal := (e).inverseMonoidal
  let back := fun g => inverse_lineator_monoidal E g (line g)
  let : ((K).comp (J)).toFunctor.Monoidal := inferInstanceAs ((H) ⋙ (L)).Monoidal
  let : (U).toFunctor.Monoidal := inferInstanceAs (𝟭 D).Monoidal
  let pair := fun g => lineatorIso_comp_monoidal (K) (J) g (back g) (line g)
  let := mapFunctorMonoidal (J) line
  let := mapFunctorMonoidal (K) back
  let := mapFunctorMonoidal (U) (id_lineator_monoidal D)
  let := mapFunctorMonoidal ((K).comp (J)) pair
  let : E.counitIso.hom.hom.IsMonoidal := inferInstanceAs (e).counit.IsMonoidal
  have := mapTransformation_monoidal ((K).comp (J)) pair (id_lineator_monoidal D)
    E.counitIso.hom
  have := mapCompIso_monoidal (K) (J) back line
  have := mapIdIso_monoidal G D
  change ((mapCompIso (K) (J)).inv ≫
    mapTransformation E.counitIso.hom ≫ (mapIdIso G D).hom).IsMonoidal
  infer_instance

end EquivariantObject
end CatLib
