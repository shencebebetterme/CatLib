/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:30:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.JointBimodule
public import CatLib.TensorCategory.Module.SimultaneousRestriction
public import CatLib.TensorCategory.Module.DualLinear

/-! # The center as the dual at a faithful exact module category

Proposition 7.12.11 identifies the simultaneous bimodule endofunctors
with the center. Here we prove the comparison with the actual dual over
a monoidal Deligne product needed in EGNO Theorem 7.16.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
attribute [local instance 2000] MonoidalLeftAction.monoidalOppositeLeftAction
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
local notation "R" => RightExactModuleFunctor C M M k
local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k
local notation "B" => BimoduleFunctor C (RightExactModuleFunctor C M M k) M M

namespace SimultaneousAction
open JointLineator hiding r
variable [hAb : Abelian (DualModuleCategory C M k)] [hLin : Linear k (DualModuleCategory C M k)]
    {E : Type*} [Category* E] [Abelian E] [Linear k E] [MonoidalCategory E]
    [MonoidalLeftAction E M]
    (T : DeligneTensorProduct.{v,u} k C (DualModuleCategory C M k) E) [T.tensor.obj.Monoidal]
    (r : SimultaneousAction T.tensor.obj)
variable [LinearModuleCategory C M k]

/-- Restriction of a right exact linear module endofunctor to both factors. -/
def toBimodule : RightExactModuleFunctor E M M k ⥤ B :=
  (rightExactModuleFunctor E M M k).ι ⋙ r.splitFunctor

instance : (toBimodule T r).Monoidal := by unfold toBimodule; infer_instance

instance : (toBimodule T r).Faithful := by unfold toBimodule; infer_instance

variable [LinearModuleCategory E M k]

instance : (toBimodule T r).Full where
  map_surjective {U V} f := by
    have e : IsModuleNatTrans E (show U.obj.toFunctor ⟶ V.obj.toFunctor from f.hom) :=
      T.isModuleNatTrans_of_pure (P := U) (Q := V) f.hom
        (r.comm_of_split (U := U.obj) (V := V.obj) f)
    exact ⟨ObjectProperty.homMk (⟨f.hom,e⟩ : U.obj ⟶ V.obj), rfl⟩

variable [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

variable (ex : IsExactModuleAction C M)

omit hAb hLin in
include ex in
/-- Exactness of the module category makes the right exactness condition
on a bimodule endofunctor automatic. -/
theorem rex (U : B) : rightExactLinear k M M U.toFunctor := by
  let (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := ModuleFunctor.additiveOfAction U.toModuleFunctor
  have h := (Functor.exact_tfae U.toFunctor).out 1 4 |>.mp
    (additive_moduleFunctor_exact k ex U.toFunctor)
  exact ⟨h.2, ModuleFunctor.linearOfAction k U.toModuleFunctor⟩

/-- The composite lineator on pairs extends to the monoidal Deligne category. -/
def ofBimoduleObj (U : B) : RightExactModuleFunctor E M M k :=
  ⟨extend T r (ofBimodule U) (rex ex U), rex ex U⟩

theorem ofBimoduleObj_lineator (U : B) (P : A) (m : M) :
    ((r.restrict (ofBimoduleObj T r ex U).obj).iso P m).hom = ((ofBimodule U).iso P m).hom :=
  restrict_extend T r (ofBimodule U) (rex ex U) P m

/-- Both original lineators are recovered. -/
def recover (U : B) : (toBimodule T r).obj (ofBimoduleObj T r ex U) ≅ U := by
  refine BimoduleFunctor.isoMk (Iso.refl _) ?_ ?_
  · intro X m
    change ((r.restrict (ofBimoduleObj T r ex U).obj).l X m).hom ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 _ ≫ leftMap U X m
    erw [Category.comp_id, actionHomRight_id, Category.id_comp, ← ofBimodule_l]
    exact ofBimoduleObj_lineator T r ex U (X, 𝟙_ D) m
  · intro Y m
    change ((r.restrict (ofBimoduleObj T r ex U).obj).r Y m).hom ≫ 𝟙 _ =
      (carrier Y).map (𝟙 _) ≫ rightMap U Y m
    erw [Category.comp_id, (carrier Y).map_id, Category.id_comp, ← ofBimodule_r]
    simp only [JointLineator.r, adapt, Iso.trans_hom, ofBimoduleObj_lineator]
    rfl

include ex in
theorem equivalence : (toBimodule T r).IsEquivalence where
  essSurj := ⟨fun U => ⟨ofBimoduleObj T r ex U, ⟨recover T r ex U⟩⟩⟩

/-- Restricting to the two commuting actions is an equivalence on endofunctors. -/
def dualBimoduleEquivalence : DualModuleCategory E M k ≌ Bᴹᵒᵖ :=
  letI := equivalence T r ex
  reversedEquivalence (toBimodule T r).asEquivalence

instance : (dualBimoduleEquivalence T r ex).functor.Monoidal :=
  inferInstanceAs (reversedFunctor (toBimodule T r)).Monoidal

instance : (dualBimoduleEquivalence T r ex).functor.Additive where
  map_add := by intros; rfl

instance : (dualBimoduleEquivalence T r ex).functor.Linear k where
  map_smul := by intros; rfl

variable (hf : IsFaithfulModuleCategory C M)

/-- EGNO Theorem 7.16.1. The dual over the product of `C` with its dual
at `M` is the Drinfeld center of `C`. -/
def dualCenterEquivalence : DualModuleCategory E M k ≌ Center C :=
  (dualBimoduleEquivalence T r ex).trans (bimoduleCenterEquivalence k C M ex hf).symm

instance : (dualCenterEquivalence T r ex hf).functor.Monoidal :=
  inferInstanceAs ((dualBimoduleEquivalence T r ex).functor ⋙
    (bimoduleCenterEquivalence k C M ex hf).inverse).Monoidal

instance : (dualCenterEquivalence T r ex hf).functor.Linear k := by
  change ((dualBimoduleEquivalence T r ex).functor ⋙
    (bimoduleCenterEquivalence k C M ex hf).inverse).Linear k
  infer_instance

end SimultaneousAction
end CatLib.DualModuleCategory
