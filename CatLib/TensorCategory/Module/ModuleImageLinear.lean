/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:00:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleImageFree
public import CatLib.TensorCategory.Module.RestrictAction

/-! # Linearity of images of internal modules -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.Monoidal Functor.OplaxMonoidal
variable {C B : Type*} [Category* C] [Category* B] [MonoidalCategory C] [MonoidalCategory B]
    (F : C ⥤ B) [F.Monoidal] (R : Mon C)
local notation "S" => F.mapMon.obj R
local notation "J" => laxImage F R

/-- Applying a tensor functor to internal modules is a module functor
for the restricted action. Its lineator is the tensorator of F. -/
@[instance_reducible] def imageLinear :
    letI := RestrictAction.action F (RightModules (S).X)
    (J).LeftLinear C := by
  let := RestrictAction.action F (RightModules (S).X)
  let : (J).LaxLeftLinear C := {
    μₗ X m := (imageAction F R X m).hom
    μₗ_naturality_left {_ _} f m := by
      apply Monad.Algebra.Hom.ext
      change (F.map f ⊗ₘ 𝟙 (F.obj m.A)) ≫ μ F _ m.A = μ F _ m.A ≫ F.map (f ⊗ₘ 𝟙 m.A)
      rw [tensorHom_id,tensorHom_id,μ_natural_left]
    μₗ_naturality_right X {m n} f := by
      apply Monad.Algebra.Hom.ext
      change (𝟙 (F.obj X) ⊗ₘ F.map f.f) ≫ μ F X n.A = μ F X m.A ≫ F.map (𝟙 X ⊗ₘ f.f)
      rw [id_tensorHom,id_tensorHom,μ_natural_right]
    μₗ_associativity X Y m := by
      apply Monad.Algebra.Hom.ext
      change μ F (X ⊗ Y) m.A ≫ F.map (α_ X Y m.A).hom =
        ((δ F X Y ⊗ₘ 𝟙 (F.obj m.A)) ≫ (α_ (F.obj X) (F.obj Y) (F.obj m.A)).hom) ≫
          (𝟙 (F.obj X) ⊗ₘ μ F Y m.A) ≫ μ F X (Y ⊗ m.A)
      apply (cancel_epi (μ F X Y ▷ F.obj m.A)).mp
      rw [tensorHom_id,id_tensorHom,Functor.LaxMonoidal.associativity,Category.assoc,← Category.assoc (μ F X Y ▷ F.obj m.A),
        ← comp_whiskerRight,μ_δ,id_whiskerRight,Category.id_comp]
    μₗ_unitality m := by
      apply Monad.Algebra.Hom.ext
      change (η F ⊗ₘ 𝟙 (F.obj m.A)) ≫ (λ_ (F.obj m.A)).hom =
        μ F (𝟙_ C) m.A ≫ F.map (λ_ m.A).hom
      apply (cancel_epi (ε F ▷ F.obj m.A)).mp
      rw [tensorHom_id,← Category.assoc,← comp_whiskerRight,ε_η,id_whiskerRight,Category.id_comp,
        Functor.LaxMonoidal.left_unitality] }
  let (X : C) (m : RightModules R.X) : IsIso (μₗ (J) X m) :=
    inferInstanceAs (IsIso (imageAction F R X m).hom)
  exact ModuleInternalHom.leftLinearOfIsIso (J)

end CatLib.RightModules
