/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:08:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.CompositionActions

/-!
# Commuting actions in functional order

For endofunctors with reversed composition, postcomposition acts on the
left and precomposition on the right. The ordinary associator of functor
composition provides interchange in this convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] endofunctorMonoidalCategory
variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]
local notation "E" A:max => BimoduleFunctor C D A A
local notation "H" => BimoduleFunctor C D M N
local notation "J" => BimoduleFunctor C D M N ⥤ BimoduleFunctor C D M N
open MonoidalLeftAction MonoidalRightAction Functor.Monoidal Functor.LaxLeftLinear
  Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
set_option maxHeartbeats 650000
variable {A B : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]
open Functor.LaxMonoidal

variable (T : A ⥤ (BimoduleFunctor C D N N)ᴹᵒᵖ) (S : B ⥤ (BimoduleFunctor C D M M)ᴹᵒᵖ)
    [T.Monoidal] [S.Monoidal]

variable (M) in
@[instance_reducible] def postLeft : MonoidalLeftAction A H :=
  actionOfMonoidalFunctorToEndofunctorMop (T ⋙ reversedFunctor (post M))

variable (N) in
@[instance_reducible] def preRight : MonoidalRightAction B H :=
  actionOfMonoidalFunctorToEndofunctor
    (S ⋙ (reversedFunctor (pre N) ⋙ (mopMopEquivalence (J)).functor))

/-- Interchange for the action on the source as a right action. -/
@[instance_reducible] def postPreLinear (Y : B) :
    letI := postLeft M T
    letI := preRight N S
    (MonoidalRightAction.actionRight H Y).LeftLinear A := by
  letI := postLeft M T
  letI := preRight N S
  refine ModuleLineator.ofTensor _
    (fun X F => associator (S.obj Y).unmop F (T.obj X).unmop) ?_ ?_ ?_
  · intro X X' f F
    apply hom_ext
    intro m
    change (T.map f).unmop.hom.app (F.toFunctor.obj ((S.obj Y).unmop.toFunctor.obj m)) ≫
      𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X F G f
    apply hom_ext
    intro m
    change (T.obj X).unmop.toFunctor.map (f.hom.app ((S.obj Y).unmop.toFunctor.obj m)) ≫
      𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X X' F
    apply hom_ext
    intro m
    let z := F.toFunctor.obj ((S.obj Y).unmop.toFunctor.obj m)
    change (𝟙 _ ≫ (μ T X X').unmop.hom.app z) ≫ 𝟙 _ =
      (T.obj X).unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (μ T X X').unmop.hom.app z
    simp only [Category.id_comp,Category.comp_id,CategoryTheory.Functor.map_id]

/-- Postcomposition by a target translation commutes with precomposition
by a source translation. -/
@[instance_reducible] def postPre :
    letI := postLeft M T
    letI := preRight N S
    BimoduleCategory A B H := by
  letI := postLeft M T
  letI := preRight N S
  letI := postPreLinear T S
  refine { translation := postPreLinear T S, naturality := ?_, tensor := ?_, unit := ?_ }
  · intro Y Z f X F
    apply hom_ext
    intro m
    change 𝟙 _ ≫ (T.obj X).unmop.toFunctor.map (F.toFunctor.map ((S.map f).unmop.hom.app m)) =
      _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    rfl
  · intro X F Y Z
    apply hom_ext
    intro m
    let a := F.toFunctor.map ((μ S Y Z).unmop.hom.app m)
    let V := (T.obj X).unmop.toFunctor
    change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ V.map a =
      V.map ((𝟙 _ ≫ 𝟙 _) ≫ a) ≫ 𝟙 _
    simp only [Category.id_comp,Category.comp_id]
  · intro X F
    apply hom_ext
    intro m
    let a := F.toFunctor.map ((η S).unmop.hom.app m)
    let V := (T.obj X).unmop.toFunctor
    change 𝟙 _ ≫ V.map a ≫ 𝟙 _ ≫ 𝟙 _ = V.map (a ≫ 𝟙 _ ≫ 𝟙 _)
    simp only [Category.id_comp,Category.comp_id]

end CatLib.BimoduleFunctor
