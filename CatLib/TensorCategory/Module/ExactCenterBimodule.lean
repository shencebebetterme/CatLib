/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:46:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactCenter
public import CatLib.TensorCategory.Module.AutomaticAdditivity
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.BimoduleRelativeTensor
public import CatLib.TensorCategory.Module.BimoduleFunctorLinear

/-! # The simultaneous dual as a category of bimodule endofunctors

Let `D = Fun_C(M,M)` with functional composition. The evaluation action of
`D` can be written as a right action of `Dᵣₑᵥ`. Thus simultaneous module
endofunctors are the bimodule endofunctors for this action and the given
left action of `C`. This is the commuting-actions formulation of EGNO 7.16.1.

Exactness of the module category ensures that every strong module
endofunctor is right exact. Additivity and linearity already follow by
testing on the tensor unit and its biproduct with itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false

section
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable {A R M : Type*} [Category* A] [Category* R] [Category* M]
    [MonoidalCategory A] [MonoidalCategory R] [MonoidalLeftAction A M]
    [MonoidalRightAction R M] [BimoduleCategory A R M]

/-- The two lineators of a bimodule functor give one natural isomorphism
for every pair of acting objects, as in EGNO (7.49). -/
def jointLineator (P : BimoduleFunctor A R M M) (X : A) (F : R) :
    P.toFunctor ⋙ MonoidalRightAction.actionRight M F ⋙ actionLeft M X ≅
      MonoidalRightAction.actionRight M F ⋙ actionLeft M X ⋙ P.toFunctor := by
  let R' := MonoidalRightAction.actionRight M F
  let L := actionLeft M X
  let i : P.toFunctor ⋙ R' ≅ R' ⋙ P.toFunctor :=
    NatIso.ofComponents (fun m => μₗIso P.asRight.toFunctor (mop F) m)
      (fun f => μₗ_naturality_right P.asRight.toFunctor (mop F) f)
  let j : P.toFunctor ⋙ L ≅ L ⋙ P.toFunctor :=
    NatIso.ofComponents (fun m => μₗIso P.toFunctor X m)
      (fun f => μₗ_naturality_right P.toFunctor X f)
  exact Functor.isoWhiskerRight i L ≪≫ Functor.isoWhiskerLeft R' j

end

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "R" => RightExactModuleFunctor C M M k
local notation "D" => DualModuleCategory C M k
local notation "B" => BimoduleFunctor C R M M
local notation "T" => BimoduleFunctor.reversedTranslations C R M

local instance exactCenterBimodule_left (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance exactCenterBimodule_right (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Evaluation as a right action of the reverse of the dual. -/
instance evaluationRight : MonoidalRightAction R M :=
  BimoduleCategory.rightAction (rightExactModuleFunctor C M M k).ι

/-- The interchange between the given action and evaluation is the
module functor structure of the evaluated endofunctor. -/
instance evaluationBimodule : BimoduleCategory C R M :=
  BimoduleCategory.ofTranslations (rightExactModuleFunctor C M M k).ι

instance evaluationRight_additive (F : R) :
    (MonoidalRightAction.actionRight M F).Additive :=
  inferInstanceAs (actionLeft M (mop F)).Additive

instance evaluationRight_linear (F : R) :
    (MonoidalRightAction.actionRight M F).Linear k := F.property.2

/-- Right translation forgets only the proofs of exactness and linearity,
which are automatic on a strong module endofunctor when `M` is exact. -/
theorem evaluationTranslationsIsEquivalence (ex : IsExactModuleAction C M) :
    (T).IsEquivalence where
  faithful := ⟨fun h => Quiver.Hom.unmop_inj <| ObjectProperty.hom_ext _ <|
    ModuleFunctor.Hom.ext <| congrArg (fun t => t.unmop.hom) h⟩
  full := ⟨fun f => ⟨(ObjectProperty.homMk f.unmop).mop, rfl⟩⟩
  essSurj := ⟨fun F => by
    let := ModuleFunctor.additiveOfAction F.unmop
    have h := (Functor.exact_tfae F.unmop.toFunctor).out 1 4 |>.mp
      (additive_moduleFunctor_exact k ex F.unmop.toFunctor)
    exact ⟨mop ⟨F.unmop, h.2, ModuleFunctor.linearOfAction k F.unmop⟩, ⟨Iso.refl F⟩⟩⟩

/-- Translation by a central object, equipped with both module structures. -/
def bimoduleCenter : Center C ⥤ Bᴹᵒᵖ :=
  centerAction C M k ⋙ RelativeCenter.push T ⋙ BimoduleFunctor.fromRelativeCenter C R M

instance bimoduleCenter_monoidal : (bimoduleCenter k C M).Monoidal := by
  unfold bimoduleCenter
  infer_instance

/-- EGNO 7.16.1. For an exact faithful action the canonical tensor functor
is an equivalence onto *all* bimodule endofunctors. -/
theorem bimoduleCenterIsEquivalence (ex : IsExactModuleAction C M)
    (hf : IsFaithfulModuleCategory C M) : (bimoduleCenter k C M).IsEquivalence := by
  let := evaluationTranslationsIsEquivalence k C M ex
  let := centerActionIsEquivalenceOfFaithful k hf
  unfold bimoduleCenter
  infer_instance

@[simp] theorem bimoduleCenter_obj (Z : Center C) :
    ((bimoduleCenter k C M).obj Z).unmop.toFunctor = actionLeft M Z.1 := rfl

instance bimoduleCenter_additive : (bimoduleCenter k C M).Additive where
  map_add {_ _ f g} := by
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_add (f := f.f) (g := g.f)

instance bimoduleCenter_linear : (bimoduleCenter k C M).Linear k where
  map_smul {_ _} f r := by
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_smul r f.f

/-- The canonical equivalence of 7.16.1 in functional composition order. -/
abbrev bimoduleCenterEquivalence (ex : IsExactModuleAction C M)
    (hf : IsFaithfulModuleCategory C M) : Center C ≌ Bᴹᵒᵖ := by
  let := bimoduleCenterIsEquivalence k C M ex hf
  exact (bimoduleCenter k C M).asEquivalence

variable (ex : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M)
local notation "E" => bimoduleCenterEquivalence k C M ex hf

instance bimoduleCenterEquivalence_monoidal : (E).functor.Monoidal :=
  bimoduleCenter_monoidal k C M

instance bimoduleCenterEquivalence_inverseMonoidal : (E).inverse.Monoidal :=
  (E).inverseMonoidal

instance bimoduleCenterEquivalence_additive : (E).functor.Additive :=
  bimoduleCenter_additive k C M

instance bimoduleCenterEquivalence_linear : (E).functor.Linear k :=
  bimoduleCenter_linear k C M

/-- The comparison of (7.49) for an arbitrary simultaneous endofunctor.
It first commutes with evaluation by `F`, then with translation by `X`. -/
def simultaneousLineator (P : B) (X : C) (F : D) (m : M) :
    X ⊙ₗ F.unmop.obj.toFunctor.obj (P.toFunctor.obj m) ≅
      P.toFunctor.obj (X ⊙ₗ F.unmop.obj.toFunctor.obj m) :=
  (jointLineator P X F.unmop).app m

/-- Under central translation, (7.49) uses the inverse lineator of
the evaluated functor followed by the central crossing. -/
theorem simultaneousLineator_translation (Z : Center C) (X : C) (F : D) (m : M) :
    (simultaneousLineator k C M ((bimoduleCenter k C M).obj Z).unmop X F m).hom =
      X ⊴ₗ (μₗIso F.unmop.obj.toFunctor Z.1 m).inv ≫
        (centralActionIso Z X (F.unmop.obj.toFunctor.obj m)).inv := by
  let i := μₗIso F.unmop.obj.toFunctor Z.1 m
  let b := centralActionIso Z X (F.unmop.obj.toFunctor.obj m)
  change X ⊴ₗ (((𝟙 _ ≫ 𝟙 _) ≫ i.inv) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ b.inv = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

end CatLib.DualModuleCategory
