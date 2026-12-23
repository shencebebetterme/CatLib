/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:51:06 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Separable
public import CatLib.TensorCategory.Module.RightModuleTransport

/-! # Free modules over an adjunction monad in the endofunctor category -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory Category MonoidalCategory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
    {D : Type*} [Category* D] {L : ModuleCat.{u} A ⥤ D} {R : D ⥤ ModuleCat.{u} A}
    (a : L ⊣ R) (h : continuousRightExact k A (L ⋙ R))

namespace FreeComparison

@[instance_reducible] def mon (a : L ⊣ R) (h : continuousRightExact k A (L ⋙ R)) : MonObj (composite h) := monadAlg a h

local notation "T" => @rightModuleMonad _ _ _ (composite h) (mon a h)
variable {X Y : RightExactEnd k A}
local notation "F" => Monad.free (T)

/-- Restrict a transformation along the left adjoint. Its components
respect the free algebra actions by naturality at the counit. -/
def lift (f : R ⋙ X.obj ⟶ R ⋙ Y.obj) : (F).obj X ⟶ (F).obj Y where
  f := ObjectProperty.homMk (Functor.whiskerLeft L f)
  h := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext Z
    rw [RightModules.free_action,RightModules.free_action]
    change f.app (L.obj (R.obj (L.obj Z))) ≫
      (α_ Y (composite h) (composite h)).hom.hom.app Z ≫
      Y.obj.map (R.map (a.counit.app (L.obj Z))) =
      ((α_ X (composite h) (composite h)).hom.hom.app Z ≫
        X.obj.map (R.map (a.counit.app (L.obj Z)))) ≫ f.app (L.obj Z)
    rw [assoc_hom,assoc_hom]
    erw [id_comp,id_comp]
    exact (f.naturality (a.counit.app (L.obj Z))).symm

/-- Insert the unit before the given transformation and apply the counit afterwards. -/
def lower (g : (F).obj X ⟶ (F).obj Y) : R ⋙ X.obj ⟶ R ⋙ Y.obj where
  app W := X.obj.map (a.unit.app (R.obj W)) ≫ g.f.hom.app (R.obj W) ≫
    Y.obj.map (R.map (a.counit.app W))
  naturality W V f := by
    have e := g.f.hom.naturality (R.map f)
    change X.obj.map (R.map (L.map (R.map f))) ≫ g.f.hom.app (R.obj V) =
      g.f.hom.app (R.obj W) ≫ Y.obj.map (R.map (L.map (R.map f))) at e
    simp only [Functor.comp_map]
    have u := a.unit.naturality (R.map f)
    have c := a.counit.naturality f
    simp only [Functor.comp_map,Functor.id_map] at u c
    erw [← X.obj.map_comp_assoc,u,X.obj.map_comp,
      assoc,← assoc _ (g.f.hom.app (R.obj V)),e]
    simp only [assoc,← Y.obj.map_comp,← R.map_comp,c]

theorem lower_lift (f : R ⋙ X.obj ⟶ R ⋙ Y.obj) : lower a h (lift a h f) = f := by
  apply NatTrans.ext
  funext W
  change X.obj.map (a.unit.app (R.obj W)) ≫ f.app (L.obj (R.obj W)) ≫
    Y.obj.map (R.map (a.counit.app W)) = f.app W
  erw [← f.naturality (a.counit.app W)]
  erw [Functor.comp_map,← X.obj.map_comp_assoc,a.right_triangle_components,X.obj.map_id,id_comp]
  rfl

theorem lift_lower (g : (F).obj X ⟶ (F).obj Y) : lift a h (lower a h g) = g := by
  apply Monad.Algebra.Hom.ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Z
  have e := g.h
  rw [RightModules.free_action,RightModules.free_action] at e
  replace e := congrArg (fun f : _ ⟶ (Y ⊗ composite h) => f.hom.app Z) e
  change g.f.hom.app (R.obj (L.obj Z)) ≫
    (α_ Y (composite h) (composite h)).hom.hom.app Z ≫
      Y.obj.map (R.map (a.counit.app (L.obj Z))) =
    ((α_ X (composite h) (composite h)).hom.hom.app Z ≫
      X.obj.map (R.map (a.counit.app (L.obj Z)))) ≫ g.f.hom.app Z at e
  rw [assoc_hom,assoc_hom] at e
  erw [id_comp,id_comp] at e
  change X.obj.map (a.unit.app (R.obj (L.obj Z))) ≫ g.f.hom.app (R.obj (L.obj Z)) ≫
    Y.obj.map (R.map (a.counit.app (L.obj Z))) = g.f.hom.app Z
  erw [e,← X.obj.map_comp_assoc,a.right_triangle_components,X.obj.map_id,id_comp]

/-- The full image of restriction is the free right module category. -/
def homEquiv (X Y : RightExactEnd k A) :
    (R ⋙ X.obj ⟶ R ⋙ Y.obj) ≃ ((F).obj X ⟶ (F).obj Y) where
  toFun := lift a h
  invFun := lower a h
  left_inv := lower_lift a h
  right_inv := lift_lower a h

end FreeComparison
end CatLib.ModuleEilenbergWatts
