/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:07:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleWhiskering
public import CatLib.TensorCategory.Module.LineatorUnit

/-!
# Commuting actions on bimodule functors

The action by precomposition commutes with the action by postcomposition
through the composition associator. The acting categories may be different.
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
variable (S : A ⥤ BimoduleFunctor C D M M) (T : B ⥤ BimoduleFunctor C D N N) [S.Monoidal] [T.Monoidal]

variable (N) in
/-- A tensor functor to source endofunctors acts by precomposition. -/
@[instance_reducible] def preAction : MonoidalLeftAction A H :=
  actionOfMonoidalFunctorToEndofunctorMop (S ⋙ pre N)

variable (M) in
/-- A tensor functor to target endofunctors acts by postcomposition. -/
@[instance_reducible] def postAction : MonoidalRightAction B H :=
  actionOfMonoidalFunctorToEndofunctor (T ⋙ post M)

theorem hom_ext {F G : H} {f p : F ⟶ G} (q : ∀ m, f.hom.app m = p.hom.app m) : f = p :=
  Hom.ext (NatTrans.ext (funext q))


theorem pre_assoc (X Y : A) (F : H) (m : M) :
    (letI := preAction N S
     (αₗ X Y F).hom.hom.app m) = F.toFunctor.map ((δ S X Y).hom.app m) := by
  change F.toFunctor.map ((δ S X Y).hom.app m) ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem post_assoc (X Y : B) (F : H) (m : M) :
    (letI := postAction M T
     (αᵣ F X Y).hom.hom.app m) = (δ T X Y).hom.app (F.toFunctor.obj m) := by
  change (δ T X Y).hom.app (F.toFunctor.obj m) ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- The associator is the interchange between pre- and postcomposition. -/
@[instance_reducible] def prePostLinear (Y : B) :
    letI := preAction N S
    letI := postAction M T
    (MonoidalRightAction.actionRight H Y).LeftLinear A := by
  letI := preAction N S
  letI := postAction M T
  refine ModuleLineator.ofTensor _
    (fun X F => (associator (S.obj X) F (T.obj Y)).symm) ?_ ?_ ?_
  · intro X X' f F
    apply hom_ext
    intro m
    change (T.obj Y).toFunctor.map (F.toFunctor.map ((S.map f).hom.app m)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X F G f
    apply hom_ext
    intro m
    change (T.obj Y).toFunctor.map (f.hom.app ((S.obj X).toFunctor.obj m)) ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    rfl
  · intro X X' F
    apply hom_ext
    intro m
    change (𝟙 _ ≫ (T.obj Y).toFunctor.map (F.toFunctor.map
      ((Functor.LaxMonoidal.μ S X X').hom.app m))) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ (T.obj Y).toFunctor.map (𝟙 _ ≫ F.toFunctor.map
        ((Functor.LaxMonoidal.μ S X X').hom.app m))
    simp only [Category.id_comp, Category.comp_id]

/-- Precomposition on the left and postcomposition on the right. -/
@[instance_reducible] def prePost :
    letI := preAction N S
    letI := postAction M T
    BimoduleCategory A B H := by
  letI := preAction N S
  letI := postAction M T
  letI := prePostLinear S T
  refine { translation := prePostLinear S T, naturality := ?_, tensor := ?_, unit := ?_ }
  · intro Y Z f X F
    apply hom_ext
    intro m
    change 𝟙 _ ≫ (T.map f).hom.app (F.toFunctor.obj ((S.obj X).toFunctor.obj m)) = _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    rfl
  · intro X F Y Z
    apply hom_ext
    intro m
    change 𝟙 _ ≫ (T.obj Z).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
        (Functor.LaxMonoidal.μ T Y Z).hom.app (F.toFunctor.obj ((S.obj X).toFunctor.obj m)) =
      (𝟙 _ ≫ (Functor.LaxMonoidal.μ T Y Z).hom.app _) ≫ 𝟙 _
    simp only [Category.id_comp,Category.comp_id,CategoryTheory.Functor.map_id]
  · intro X F
    apply hom_ext
    intro m
    change 𝟙 _ ≫ (η T).hom.app (F.toFunctor.obj ((S.obj X).toFunctor.obj m)) ≫ 𝟙 _ = _ ≫ 𝟙 _
    erw [Category.id_comp]
    rfl

end CatLib.BimoduleFunctor
