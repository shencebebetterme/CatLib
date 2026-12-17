/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:09:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictionEquivalence
public import CatLib.TensorCategory.Module.MoritaIntertwiner

/-! # Change of the source and of the acting category for module functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

namespace RightExactModuleFunctor
variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    (P : Type*) [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
set_option backward.isDefEq.respectTransparency false

/-- A module equivalence of sources induces an equivalence on right exact
linear module functors into any fixed target. -/
theorem precompose_isEquivalence (J : RightExactModuleFunctor C M N k)
    [J.obj.toFunctor.IsEquivalence] : (precompose P J).IsEquivalence := by
  let W := precompose P J
  let ff := ModuleFunctor.precomposeFullyFaithful (P := P) J.obj
  let : W.Faithful := { map_injective := fun h =>
    ObjectProperty.hom_ext _ (ff.map_injective (congrArg (fun f => f.hom) h)) }
  let : W.Full := {
    map_surjective := fun a => ⟨ObjectProperty.homMk (ff.preimage a.hom),
      ObjectProperty.hom_ext _ (ff.map_preimage a.hom)⟩ }
  let T : ModuleEquivalence C M N := { toModuleFunctor := J.obj }
  let : T.toFunctor.Linear k := J.property.2
  let U : RightExactModuleFunctor C N M k :=
    ⟨T.inverse.toModuleFunctor, ModuleFunctor.inverse_rightExactLinear k T⟩
  let : W.EssSurj := {
    mem_essImage F := ⟨(precompose P U).obj F,
      ⟨ObjectProperty.isoMk _ (ModuleFunctor.cancelSource _ _ T.unitIso.symm F.obj)⟩⟩ }
  exact (show W.IsEquivalence from {})

end RightExactModuleFunctor

namespace RestrictAction
open MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

/-- Restriction commutes with composition. The comparison is the identity on objects. -/
def compIso {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C]
    [MonoidalCategory E] (e : C ⥤ E) [e.Monoidal]
    {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    [MonoidalLeftAction E X] [MonoidalLeftAction E Y] [MonoidalLeftAction E Z]
    (F : ModuleFunctor E X Y) (G : ModuleFunctor E Y Z) :
    letI := action e X
    letI := action e Y
    letI := action e Z
    (restrict e F).comp (restrict e G) ≅ restrict e (F.comp G) := by
  letI := action e X
  letI := action e Y
  letI := action e Z
  refine ModuleFunctor.isoMk (Iso.refl (F.toFunctor ⋙ G.toFunctor)) ?_ ?_ <;>
    intro a m <;> change _ ≫ 𝟙 _ = a ⊴ₗ 𝟙 _ ≫ _ <;>
    rw [Category.comp_id, actionHomRight_id, Category.id_comp] <;> rfl

end RestrictAction

namespace MoritaIntertwiner
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] (e : C ⥤ E) [e.Monoidal]
    {M X : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* X] [Abelian X] [Linear k X] [MonoidalLeftAction E X]
    (Y : Type*) [Category* Y] [Abelian Y] [Linear k Y] [MonoidalLeftAction E Y]
    (K : (DualModuleCategory C M k)ᴹᵒᵖ ⥤ (DualModuleCategory E X k)ᴹᵒᵖ) [K.Monoidal]
    (J : letI := RestrictAction.action e X; RightExactModuleFunctor C M X k)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "S" => RightExactModuleFunctor E X Y k

/-- First restrict the acting category along e, then precompose with J. -/
def comparison :
    letI := RestrictAction.action e Y
    S ⥤ RightExactModuleFunctor C M Y k := by
  letI := RestrictAction.action e X
  letI := RestrictAction.action e Y
  exact RestrictAction.restrictionExact e X Y k ⋙ RightExactModuleFunctor.precompose Y J

/-- Equivalences in both arguments induce an equivalence of the underlying categories. -/
theorem comparison_isEquivalence [e.IsEquivalence]
    (h : letI := RestrictAction.action e X; J.obj.toFunctor.IsEquivalence) :
    letI := RestrictAction.action e Y
    (comparison e Y J).IsEquivalence := by
  let := RestrictAction.action e X
  let := RestrictAction.action e Y
  let := RestrictAction.restrictionExact_isEquivalence e X Y k
  let := RightExactModuleFunctor.precompose_isEquivalence Y J
  unfold comparison
  infer_instance

variable (s : letI := RestrictAction.action e X; MoritaIntertwiner (k := k) e K J.obj)

/-- The lineator is obtained by applying F to the comparison at J. -/
def lineator (a : D) (F : S) :
    letI := RestrictAction.action e Y
    letI := RestrictAction.action K (RightExactModuleFunctor E X Y k)
    a ⊙ₗ (comparison e Y J).obj F ≅ (comparison e Y J).obj (a ⊙ₗ F) := by
  letI := RestrictAction.action e X
  letI := RestrictAction.action e Y
  letI := RestrictAction.action K (RightExactModuleFunctor E X Y k)
  let G := RestrictAction.restrict e F.obj
  let A := a.unmop.unmop.obj
  let B := RestrictAction.restrict e (K.obj a).unmop.unmop.obj
  exact ObjectProperty.isoMk _
    ((ModuleFunctor.compAssoc A J.obj G).symm ≪≫
      (ModuleFunctor.postcompose G M).mapIso (s.iso a) ≪≫
      ModuleFunctor.compAssoc J.obj B G ≪≫
      (ModuleFunctor.precompose J.obj Y).mapIso
        (RestrictAction.compIso e (K.obj a).unmop.unmop.obj F.obj))

end MoritaIntertwiner
end CatLib
