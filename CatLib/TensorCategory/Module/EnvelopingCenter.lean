/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:11:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.EnvelopingRestriction
public import CatLib.TensorCategory.Center.Dominance
public import CatLib.TensorCategory.Module.DualLinear

/-! # The center as the dual over a monoidal Deligne product

This is the comparison in EGNO Proposition 7.13.8. For any presentation of the
enveloping category acting regularly on `C`, restricting a right exact linear
module endofunctor to the two factors is a monoidal equivalence with regular
bimodule endofunctors. Composing with the usual description by central
objects gives the result, with functional composition as the dual tensor.

No semisimplicity, splitness or algebraic closure is needed for the comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.RegularEnvelopingAction

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear SandwichLineator
open scoped MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
universe v u
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {E : Type*} [Category* E] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalLeftAction E C]
  (T : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)

local notation "B" => BimoduleFunctor C C C C
local notation "D" => RightExactModuleFunctor E C C k

/-- Restriction of a right exact linear module endofunctor to both factors. -/
def toBimodule : D ⥤ B :=
  (rightExactModuleFunctor E C C k).ι ⋙ r.splitFunctor

instance : (toBimodule T r).Monoidal := by unfold toBimodule; infer_instance

instance : (toBimodule T r).Faithful := by unfold toBimodule; infer_instance

variable [LinearModuleCategory E C k]

instance : (toBimodule T r).Full where
  map_surjective {U V} f := by
    have e : IsModuleNatTrans E (show U.obj.toFunctor ⟶ V.obj.toFunctor from f.hom) :=
      T.isModuleNatTrans_of_pure (P := U) (Q := V) f.hom
        (r.comm_of_split (U := U.obj) (V := V.obj) f)
    exact ⟨ObjectProperty.homMk (⟨f.hom,e⟩ : U.obj ⟶ V.obj), rfl⟩

variable [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- A regular bimodule endofunctor is automatically exact and linear, so
its simultaneous lineator extends over the entire Deligne category. -/
def ofBimoduleObj (U : B) : D :=
  let h : rightExactLinear k C C U.toFunctor := ⟨(BimoduleFunctor.regular_exact U).2, inferInstance⟩
  ⟨extend T r (ofBimodule U) h, h⟩

theorem ofBimoduleObj_lineator (U : B) (P : C × Cᴹᵒᵖ) (m : C) :
    ((r.restrict (ofBimoduleObj T r U).obj).iso P m).hom = ((ofBimodule U).iso P m).hom :=
  restrict_extend T r (ofBimodule U)
    ⟨(BimoduleFunctor.regular_exact U).2, inferInstance⟩ P m

/-- The identity of the original functor identifies the two recovered
lineators with the initial left and right ones. -/
def recover (U : B) : (toBimodule T r).obj (ofBimoduleObj T r U) ≅ U := by
  refine BimoduleFunctor.isoMk (Iso.refl _) ?_ ?_
  · intro X m
    change ((r.restrict (ofBimoduleObj T r U).obj).l X m).hom ≫ 𝟙 _ =
      X ◁ 𝟙 _ ≫ leftMap U X m
    rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← ofBimodule_l]
    simp only [l, adapt, Iso.trans_hom, ofBimoduleObj_lineator]
    rfl
  · intro Y m
    change ((r.restrict (ofBimoduleObj T r U).obj).r Y.unmop m).hom ≫ 𝟙 _ =
      𝟙 _ ▷ Y.unmop ≫ rightMap U Y.unmop m
    rw [Category.comp_id, id_whiskerRight, Category.id_comp, ← ofBimodule_r]
    simp only [SandwichLineator.r, adapt, Iso.trans_hom, ofBimoduleObj_lineator]
    rfl

instance : (toBimodule T r).IsEquivalence where
  essSurj := ⟨fun U => ⟨ofBimoduleObj T r U, ⟨recover T r U⟩⟩⟩

/-- The special case of Exercise 7.4.3 needed in EGNO 7.13.8.
The two tensor products here use functional composition. -/
def dualBimoduleEquivalence : DualModuleCategory E C k ≌ Bᴹᵒᵖ :=
  reversedEquivalence (toBimodule T r).asEquivalence

instance : (dualBimoduleEquivalence T r).functor.Monoidal :=
  inferInstanceAs (reversedFunctor (toBimodule T r)).Monoidal

instance : (dualBimoduleEquivalence T r).functor.Additive where
  map_add := by intros; rfl

instance : (dualBimoduleEquivalence T r).functor.Linear k where
  map_smul := by intros; rfl

/-- EGNO Proposition 7.13.8 for a chosen regular Deligne action. The functor
from the dual to the center is the two-sided restriction followed by
evaluation at the tensor unit and extraction of the half-braiding. -/
def dualCenterEquivalence : DualModuleCategory E C k ≌ Center C :=
  (dualBimoduleEquivalence T r).trans (BimoduleFunctor.regularCenterEquivalence C).symm

instance : (dualCenterEquivalence T r).functor.Monoidal :=
  inferInstanceAs ((dualBimoduleEquivalence T r).functor ⋙
    (BimoduleFunctor.regularCenterEquivalence C).inverse).Monoidal

instance : (dualCenterEquivalence T r).functor.Linear k :=
  by
    change ((dualBimoduleEquivalence T r).functor ⋙
      (BimoduleFunctor.regularCenterEquivalence C).inverse).Linear k
    infer_instance

end CatLib.InternalHochschild.RegularEnvelopingAction
