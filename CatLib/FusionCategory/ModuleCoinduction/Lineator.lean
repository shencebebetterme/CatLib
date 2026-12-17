/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:24:53 +08:00
-/
module

public import CatLib.FusionCategory.ModuleCoinduction.End

/-! # Module structure of the coinduced functor

The left lineator is precomposition in the end with X ↦ X ⊗ Y.
The action pentagon makes this a lax action, and rigidity gives the inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleCoinduction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  (F : M ⥤ N) [F.Additive] [F.Linear ℂ]

def left (Y : C) (m : M) : Y ⊙ₗ obj C F m ⟶ obj C F (Y ⊙ₗ m) :=
  lift C F (m := Y ⊙ₗ m) (fun X =>
    (αₗ X Y (obj C F m)).inv ≫ ev C F m (X ⊗ Y) ≫ F.map (αₗ X Y m).hom) (by
      intro X Z g
      have eq := ev_nat C F m (g ▷ Y)
      rw [whiskerRight_actionHomLeft,whiskerRight_actionHomLeft,F.map_comp,
        F.map_comp,Category.assoc,Category.assoc] at eq
      simpa only [Category.assoc,Iso.inv_hom_id_assoc,← F.map_comp,Iso.inv_hom_id,
        F.map_id,Category.comp_id] using
        (αₗ X Y (obj C F m)).inv ≫= eq =≫ F.map (αₗ Z Y m).hom)

@[reassoc] theorem left_ev (Y : C) (m : M) (X : C) :
    X ⊴ₗ left C F Y m ≫ ev C F (Y ⊙ₗ m) X =
      (αₗ X Y (obj C F m)).inv ≫ ev C F m (X ⊗ Y) ≫ F.map (αₗ X Y m).hom := by
  unfold left
  rw [← app,lift,Equiv.apply_symm_apply]

omit [Fintype (SimpleClass C)] [LinearModuleCategory C N ℂ] [Abelian N] [Linear ℂ N] in
@[reassoc] theorem nested {n n' : N} (f : n ⟶ n') (X Y : C) :
    X ⊴ₗ (Y ⊴ₗ f) ≫ (αₗ X Y n').inv = (αₗ X Y n).inv ≫ (X ⊗ Y) ⊴ₗ f := by
  rw [tensor_actionHomRight,Iso.inv_hom_id_assoc]

@[instance_reducible] def lax : (functor C F).LaxLeftLinear C where
  μₗ := left C F
  μₗ_naturality_left {X Y} g m := by
    apply ext C F
    intro T
    simp only [functor,actionHomRight_comp,Category.assoc,left_ev,map_ev',left_ev_assoc]
    have eq := ev_nat C F m (T ◁ g)
    rw [whiskerLeft_actionHomLeft,whiskerLeft_actionHomLeft] at eq
    simpa only [Category.assoc,Iso.inv_hom_id_assoc,← F.map_comp,Iso.inv_hom_id,
      F.map_id,Category.comp_id] using
      (αₗ T X (obj C F m)).inv ≫= eq =≫ F.map (αₗ T Y m).hom
  μₗ_naturality_right X {m n} f := by
    apply ext C F
    intro T
    simp only [functor,actionHomRight_comp,Category.assoc,left_ev,map_ev',left_ev_assoc]
    rw [nested_assoc,map_ev'_assoc,tensor_actionHomRight,F.map_comp,F.map_comp]
    simp only [Category.assoc,← F.map_comp,Iso.inv_hom_id,Category.comp_id]
  μₗ_associativity X Y m := by
    apply ext C F
    intro T
    simp only [functor,actionHomRight_comp,Category.assoc,left_ev,map_ev',left_ev_assoc]
    rw [nested_assoc,left_ev_assoc]
    apply (cancel_epi ((α_ T X Y).hom ⊵ₗ obj C F m ≫
      (αₗ T (X ⊗ Y) (obj C F m)).hom)).mp
    simp only [Category.assoc,Iso.hom_inv_id_assoc,ev_nat_assoc,← F.map_comp,
      associator_actionHom,associator_actionHom_assoc]
  μₗ_unitality m := by
    apply ext C F
    intro T
    simp only [functor,actionHomRight_comp,Category.assoc,map_ev',left_ev_assoc]
    have eq := ev_nat C F m (ρ_ T).hom
    rw [rightUnitor_actionHom,rightUnitor_actionHom] at eq
    simpa only [Category.assoc,Iso.inv_hom_id_assoc,← F.map_comp] using
      (αₗ T (𝟙_ C) (obj C F m)).inv ≫= eq

def coind : ModuleFunctor C M N := by
  letI := lax C F
  exact { toFunctor := functor C F, linear := ModuleLineator.strong (C := C) _ }

end CatLib.ModuleCoinduction
