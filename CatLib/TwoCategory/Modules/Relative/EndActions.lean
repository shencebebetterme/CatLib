/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:45:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteBimoduleIntertwiner
public import CatLib.TensorCategory.Module.FiniteBimoduleEvaluation
public import CatLib.TensorCategory.Module.BalancedChange

/-! # The two central actions on bimodule endofunctors

The right action precomposes with a right translation. Evaluating at a
module object and using the half-braiding transports this action into
ordinary right translation. The left action already acts pointwise.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe v u
variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] (M : FiniteBimoduleCategory.{u,v} k C D)
local notation "L" => M.centerLeft ⋙ Center.forget M.endCat
local notation "R" => M.centerRight ⋙ Center.forget M.endCat

@[instance_reducible] def endLeftAction : MonoidalLeftAction (Center C) M.endCat :=
  RestrictAction.action (L) M.endCat

@[instance_reducible] def endRightAction : MonoidalRightAction (Center D) M.endCat :=
  RestrictAction.right (R) M.endCat

attribute [local instance] endLeftAction endRightAction

theorem endLeft_map {F G : M.endCat} {X Y : Center C} (f : F ⟶ G) (g : X ⟶ Y)
    (m : M.carrier) :
    (M.eval m).map (g ⊙ₗₘ f) = g.f ⊙ₗₘ (M.eval m).map f := by
  rw [actionHom_def g f, actionHom_def g.f, (M.eval m).map_comp]
  rfl

/-- Exchange right precomposition with right translation of the value. -/
def endRightIso (m : M.carrier) (F : M.endCat) (Z : Center D) :
    (M.eval m).obj (F ⊙ᵣ Z) ≅ (M.eval m).obj F ⊙ᵣ Z.1 :=
  (M.eval m).mapIso ((M.centerRight.obj Z).2.β F).symm

@[reassoc] theorem endRight_map {F G : M.endCat} {X Y : Center D} (f : F ⟶ G) (g : X ⟶ Y)
    (m : M.carrier) :
    (M.eval m).map (f ⊙ᵣₘ g) ≫ (M.endRightIso m G Y).hom =
      (M.endRightIso m F X).hom ≫ ((M.eval m).map f ⊙ᵣₘ g.f) := by
  have h : (f ⊗ₘ (M.centerRight.map g).f) ≫ ((M.centerRight.obj Y).2.β G).inv =
      ((M.centerRight.obj X).2.β F).inv ≫ ((M.centerRight.map g).f ⊗ₘ f) := by
    apply (cancel_epi ((M.centerRight.obj X).2.β F).hom).mp
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def', Iso.hom_inv_id_assoc, ← assoc, ← assoc,
      ← (M.centerRight.obj X).2.naturality, assoc, assoc, ← assoc ((M.centerRight.obj X).2.β G).hom,
      ← (M.centerRight.map g).comm G, assoc, Iso.hom_inv_id, comp_id]
  rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def]
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def'] at h
  have a := congrArg (M.eval m).map h
  rw [(M.eval m).map_comp, (M.eval m).map_comp ((M.centerRight.obj X).2.β F).inv] at a
  exact a


theorem endLeft_assoc (X Y : Center C) (F : M.endCat) (m : M.carrier) :
    (M.eval m).map (αₗ X Y F).hom = (αₗ X.1 Y.1 ((M.eval m).obj F)).hom := by
  apply (cancel_epi ((M.eval m).map (αₗ X Y F).inv)).mp
  rw [← (M.eval m).map_comp, Iso.inv_hom_id, (M.eval m).map_id]
  change 𝟙 _ = (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (αₗ X.1 Y.1 ((M.eval m).obj F)).inv) ≫ _
  rw [id_comp, id_comp, id_comp, Iso.inv_hom_id]

theorem endLeft_unit (F : M.endCat) (m : M.carrier) :
    (M.eval m).map (λₗ[Center C] F).hom = (λₗ[C] ((M.eval m).obj F)).hom := by
  apply (cancel_epi ((M.eval m).map (λₗ[Center C] F).inv)).mp
  rw [← (M.eval m).map_comp, Iso.inv_hom_id, (M.eval m).map_id]
  change 𝟙 _ = (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (λₗ[C] ((M.eval m).obj F)).inv) ≫ _
  rw [id_comp, id_comp, id_comp, Iso.inv_hom_id]

open Functor.OplaxLeftLinear

theorem endRightIso_hom (m : M.carrier) (F : M.endCat) (Z : Center D) :
    (M.endRightIso m F Z).hom = δₗ (M.endEmbedding.obj F).unmop.toFunctor (mop Z.1) m := rfl

theorem endRight_unit (F : M.endCat) (m : M.carrier) :
    (M.endRightIso m F (𝟙_ (Center D))).hom ≫ (ρᵣ[D] ((M.eval m).obj F)).hom =
      (M.eval m).map (ρᵣ[Center D] F).hom := by
  apply (cancel_epi ((M.eval m).map (ρᵣ[Center D] F).inv)).mp
  rw [← (M.eval m).map_comp, Iso.inv_hom_id, (M.eval m).map_id, endRightIso_hom]
  let A := (M.endEmbedding.obj F).unmop.toFunctor
  change (𝟙 _ ≫ A.map (𝟙 _ ≫ (ρᵣ[D] m).inv ≫ m ⊴ᵣ 𝟙 (𝟙_ D))) ≫ _ = _
  rw [MonoidalRightAction.actionHomRight_id, comp_id, id_comp, id_comp]
  rw [← assoc]
  erw [← δₗ_unitality_inv (C := Dᴹᵒᵖ) A, Iso.inv_hom_id]
  rfl

local notation "H" F:max => (M.endEmbedding.obj F).unmop.toFunctor

theorem endRight_assoc_inv (F : M.endCat) (X Y : Center D) (m : M.carrier) :
    (M.eval m).map (αᵣ F X Y).inv =
      (H F).map ((αᵣ m Y.1 X.1).inv ≫ m ⊴ᵣ (X.2.β Y.1).inv) := by
  change 𝟙 _ ≫ (H F).map (𝟙 _ ≫ (αᵣ m Y.1 X.1).inv ≫
    m ⊴ᵣ (Functor.LaxMonoidal.μ (CenterOpposite.functor D) X Y).f.unmop) = _
  rw [CenterOpposite.μ_unmop, id_comp, id_comp]

theorem endRightIso_tensor (F : M.endCat) (X Y : Center D) (m : M.carrier) :
    (M.endRightIso m (F ⊙ᵣ X) Y).hom =
      (H F).map ((αᵣ m Y.1 X.1).inv ≫ m ⊴ᵣ (X.2.β Y.1).inv ≫ (αᵣ m X.1 Y.1).hom) ≫
        δₗ (H F) (mop Y.1) (m ⊙ᵣ X.1) := by
  rw [endRightIso_hom]
  change 𝟙 _ ≫ (H F).map _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [id_comp, id_comp, comp_id]
  rfl

theorem endRight_assoc (F : M.endCat) (X Y : Center D) (m : M.carrier) :
    (M.eval m).map (αᵣ F X Y).hom ≫ (M.endRightIso m (F ⊙ᵣ X) Y).hom ≫
      (M.endRightIso m F X).hom ⊵ᵣ Y.1 =
    (M.endRightIso m F (X ⊗ Y)).hom ≫ (αᵣ ((M.eval m).obj F) X.1 Y.1).hom := by
  apply (cancel_epi ((M.eval m).map (αᵣ F X Y).inv)).mp
  rw [← assoc, ← (M.eval m).map_comp, Iso.inv_hom_id, (M.eval m).map_id, id_comp,
    endRight_assoc_inv, endRightIso_tensor, endRightIso_hom, endRightIso_hom,
    ← assoc, (H F).map_comp, assoc]
  erw [δₗ_associativity (H F) (mop Y.1) (mop X.1) m]
  rw [← (H F).map_comp_assoc, assoc, ← (H F).map_comp_assoc]
  rfl

end CatLib.FiniteBimoduleCategory
