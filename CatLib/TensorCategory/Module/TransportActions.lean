/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:30:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctors
public import CatLib.TensorCategory.Module.InternalRightModules

/-! # Transport of algebra actions along module functors

A lax module functor carries left actions to left actions. For a fully
faithful strong module functor every action on an image object lifts uniquely.
Applied to right modules this transports the left action of a bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace ModuleFunctor
variable {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D] [Category* E]
  [MonoidalLeftAction C D] [MonoidalLeftAction C E]
variable (F : D ⥤ E) [F.LaxLeftLinear C] (A : C) [MonObj A] {Y : D}

/-- Apply a module functor to an action map, using its lineator. -/
def mapAction (a : A ⊙ₗ Y ⟶ Y) : A ⊙ₗ F.obj Y ⟶ F.obj Y := μₗ F A Y ≫ F.map a

theorem mapAction_unit (a : A ⊙ₗ Y ⟶ Y) : η[A] ⊵ₗ F.obj Y ≫ mapAction F A a =
    μₗ F (𝟙_ C) Y ≫ F.map (η[A] ⊵ₗ Y ≫ a) := by simp [mapAction]

theorem mapAction_mul (a : A ⊙ₗ Y ⟶ Y) : μ[A] ⊵ₗ F.obj Y ≫ mapAction F A a =
    μₗ F (A ⊗ A) Y ≫ F.map (μ[A] ⊵ₗ Y ≫ a) := by simp [mapAction]

omit [MonObj A] in
theorem mapAction_twice (a : A ⊙ₗ Y ⟶ Y) :
    (αₗ A A (F.obj Y)).hom ≫ A ⊴ₗ mapAction F A a ≫ mapAction F A a =
      μₗ F (A ⊗ A) Y ≫ F.map ((αₗ A A Y).hom ≫ A ⊴ₗ a ≫ a) := by
  simp [mapAction, Category.assoc]

/-- The induced left module structure on the image of a left module. -/
@[instance_reducible] def mapModObj (Y : D) [ModObj A Y] : ModObj A (F.obj Y) where
  smul := mapAction F A γ[A,Y]
  one_smul := by rw [mapAction_unit, ModObj.one_smul, ← μₗ_unitality]
  mul_smul := by rw [mapAction_mul, mapAction_twice, ModObj.mul_smul]

end ModuleFunctor

namespace ModuleFunctor
variable {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D] [Category* E]
  [MonoidalLeftAction C D] [MonoidalLeftAction C E]
variable (F : D ⥤ E) [F.LeftLinear C] [F.Full] [F.Faithful] (A : C) [MonObj A] (Y : D)

/-- A fully faithful strong module functor lifts left algebra structures
from each image object. -/
@[instance_reducible] def liftModObj [ModObj A (F.obj Y)] : ModObj A Y := by
  let a := F.preimage ((μₗIso F A Y).inv ≫ γ[A,F.obj Y])
  have ha : mapAction F A a = γ[A,F.obj Y] := by simp [a, mapAction]
  refine { smul := a, one_smul := ?_, mul_smul := ?_ }
  · apply F.map_injective
    apply (cancel_epi (μₗ F (𝟙_ C) Y)).1
    rw [← mapAction_unit, ha, ModObj.one_smul, μₗ_unitality]
  · apply F.map_injective
    apply (cancel_epi (μₗ F (A ⊗ A) Y)).1
    rw [← mapAction_mul, ← mapAction_twice, ha, ModObj.mul_smul]

@[simp] theorem map_liftModObj [ModObj A (F.obj Y)] :
    mapAction F A (liftModObj F A Y).smul = γ[A,F.obj Y] := by
  change μₗ F A Y ≫ F.map (F.preimage ((μₗIso F A Y).inv ≫ γ[A,F.obj Y])) = _
  simp

end ModuleFunctor

namespace Bimodule
variable {C : Type*} [Category* C] [MonoidalCategory C] {R A : Mon C}

/-- Underlying right module of an internal bimodule. -/
def right (P : Bimod R A) : RightModules A.X :=
  RightModules.ofAction { act := P.actRight, unit := P.actRight_one, assoc := P.right_assoc }

/-- Commuting actions are exactly a left module structure internal to the
category of right modules. -/
instance left (P : Bimod R A) : ModObj R.X (right P) where
  smul := {
    f := P.actLeft
    h := by
      change _ = ((α_ _ _ _).hom ≫ R.X ◁ P.actRight) ≫ P.actLeft
      rw [Category.assoc]; exact P.middle_assoc }
  one_smul := by
    apply Monad.Algebra.Hom.ext
    change (η[R.X] ⊗ₘ 𝟙 P.X) ≫ P.actLeft = _
    rw [tensorHom_id]; exact P.one_actLeft
  mul_smul := by
    apply Monad.Algebra.Hom.ext
    change (μ[R.X] ⊗ₘ 𝟙 P.X) ≫ P.actLeft =
      (α_ _ _ _).hom ≫ (𝟙 R.X ⊗ₘ P.actLeft) ≫ P.actLeft
    rw [tensorHom_id, id_tensorHom]; exact P.left_assoc

/-- Assemble a bimodule from a left action in a category of right modules. -/
def ofLeftAction (R : Mon C) (M : RightModules A.X) [ModObj R.X M] : Bimod R A where
  X := M.A
  actLeft := (γ[R.X,M]).f
  actRight := M.a
  actRight_one := M.action.unit
  right_assoc := M.action.assoc
  middle_assoc := by rw [← Category.assoc]; exact (γ[R.X,M]).h
  one_actLeft := by
    have eq := congrArg Monad.Algebra.Hom.f (ModObj.one_smul (M := R.X) M)
    change (η[R.X] ⊗ₘ 𝟙 M.A) ≫ _ = (λ_ M.A).hom at eq
    simpa only [tensorHom_id] using eq
  left_assoc := by
    have eq := congrArg Monad.Algebra.Hom.f (ModObj.mul_smul (M := R.X) M)
    change (μ[R.X] ⊗ₘ 𝟙 M.A) ≫ _ = (α_ _ _ _).hom ≫ (𝟙 R.X ⊗ₘ (γ[R.X,M]).f) ≫ _ at eq
    simpa only [tensorHom_id, id_tensorHom] using eq

end Bimodule
namespace Bimodule
variable {C : Type*} [Category* C] [MonoidalCategory C] {R A B : Mon C}

/-- Forget the left action of a bimodule isomorphism. -/
def rightIso {P Q : Bimod R A} (e : P ≅ Q) : right P ≅ right Q where
  hom := { f := e.hom.hom, h := e.hom.right_act_hom.symm }
  inv := { f := e.inv.hom, h := e.inv.right_act_hom.symm }
  hom_inv_id := Monad.Algebra.Hom.ext (congrArg Bimod.Hom.hom e.hom_inv_id)
  inv_hom_id := Monad.Algebra.Hom.ext (congrArg Bimod.Hom.hom e.inv_hom_id)

/-- Upgrade an isomorphism of right modules which intertwines the left actions. -/
def isoOfRightIso {P Q : Bimod R A} (e : right P ≅ right Q)
    (w : γ[R.X,right P] ≫ e.hom = R.X ⊴ₗ e.hom ≫ γ[R.X,right Q]) : P ≅ Q :=
  Bimod.isoOfIso ((rightModuleMonad A.X).forget.mapIso e) (by
    have h := congrArg Monad.Algebra.Hom.f w
    change P.actLeft ≫ e.hom.f = (𝟙 R.X ⊗ₘ e.hom.f) ≫ Q.actLeft at h
    change P.actLeft ≫ e.hom.f = R.X ◁ e.hom.f ≫ Q.actLeft
    simpa only [id_tensorHom] using h) e.hom.h.symm

variable (F : RightModules A.X ⥤ RightModules B.X) [F.LeftLinear C]

/-- Apply a module functor to the right module and transport the commuting left action. -/
def image (P : Bimod R A) : Bimod R B :=
  letI := ModuleFunctor.mapModObj F R.X (right P)
  ofLeftAction R (F.obj (right P))

theorem image_action (P : Bimod R A) :
    γ[R.X,right (image F P)] = μₗ F R.X (right P) ≫ F.map γ[R.X,right P] := rfl

theorem rightIso_comm {P Q : Bimod R A} (e : P ≅ Q) :
    γ[R.X,right P] ≫ (rightIso e).hom = R.X ⊴ₗ (rightIso e).hom ≫ γ[R.X,right Q] := by
  apply Monad.Algebra.Hom.ext
  change _ = (𝟙 R.X ⊗ₘ e.hom.hom) ≫ _
  rw [id_tensorHom]
  exact e.hom.left_act_hom

/-- The image construction respects bimodule isomorphisms. -/
def imageIso {P Q : Bimod R A} (e : P ≅ Q) : image F P ≅ image F Q :=
  isoOfRightIso (F.mapIso (rightIso e)) (by
    change (μₗ F R.X (right P) ≫ F.map γ[R.X,right P]) ≫ F.map (rightIso e).hom =
      R.X ⊴ₗ F.map (rightIso e).hom ≫ μₗ F R.X (right Q) ≫ F.map γ[R.X,right Q]
    rw [Category.assoc, μₗ_naturality_right_assoc, ← F.map_comp, rightIso_comm, F.map_comp])

/-- Isomorphisms of images lift along a fully faithful module functor. -/
def preimageIso [F.Full] [F.Faithful] {P Q : Bimod R A} (e : image F P ≅ image F Q) :
    P ≅ Q := by
  let e' : F.obj (right P) ≅ F.obj (right Q) := rightIso e
  let d := F.preimageIso e'
  refine isoOfRightIso d ?_
  apply F.map_injective
  apply (cancel_epi (μₗ F R.X (right P))).1
  have comm : γ[R.X,right (image F P)] ≫ e'.hom = R.X ⊴ₗ e'.hom ≫ γ[R.X,right (image F Q)] := by
    apply Monad.Algebra.Hom.ext
    change _ = (𝟙 R.X ⊗ₘ e.hom.hom) ≫ _
    rw [id_tensorHom]
    exact e.hom.left_act_hom
  change (μₗ F R.X (right P) ≫ F.map γ[R.X,right P]) ≫ e'.hom =
    R.X ⊴ₗ e'.hom ≫ μₗ F R.X (right Q) ≫ F.map γ[R.X,right Q] at comm
  have eq : F.map d.hom = e'.hom := F.map_preimage _
  rw [← eq, Category.assoc, μₗ_naturality_right_assoc] at comm
  simpa only [Functor.map_comp] using comm

/-- Any target bimodule lifts, up to isomorphism, along a module equivalence. -/
def preimage [F.IsEquivalence] (P : Bimod R B) : Σ Q : Bimod R A, image F Q ≅ P := by
  let Y := F.objPreimage (right P)
  let e := F.objObjPreimageIso (right P)
  let : IsMonHom (Iso.refl R.X).hom := inferInstanceAs (IsMonHom (𝟙 R.X))
  letI target : ModObj R.X (F.obj Y) := ModObj.ofIso (Iso.refl R.X) e.symm
  letI := ModuleFunctor.liftModObj F R.X Y
  let Q : Bimod R A := ofLeftAction R Y
  refine ⟨Q, isoOfRightIso e ?_⟩
  change ModuleFunctor.mapAction F R.X (ModuleFunctor.liftModObj F R.X Y).smul ≫ e.hom =
    R.X ⊴ₗ e.hom ≫ γ[R.X,right P]
  rw [ModuleFunctor.map_liftModObj]
  change (((𝟙 R.X) ⊙ₗₘ e.hom) ≫ γ[R.X,right P] ≫ e.inv) ≫ e.hom = _
  simp

end Bimodule
end CatLib
