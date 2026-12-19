/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:04:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionMonoidal

/-! # Linearity of the marked slice over the lifted dual -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    (i : A ⥤ B) [i.Monoidal]

variable (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
local notation "D" => DualModuleCategory A M k
local notation "E" => DualModuleCategory B N k
set_option quotPrecheck false
local notation "J" => (letI := RestrictAction.action i N; I.obj.toFunctor)
variable [(orbit i I).IsEquivalence]
local notation "L" => lift i I
local notation "v₀" => atSlice i I

/-- The original marked functor is equivariant for the dual action
through the monoidal lift. -/
@[instance_reducible] def dualLinear :
    letI := RestrictAction.action (L) N
    (J).LeftLinear (D) := by
  let := RestrictAction.action (L) N
  let : (J).LaxLeftLinear (D) := {
    μₗ X m := (v₀ X m).hom
    μₗ_naturality_left {_ _} f m := natural i I f m
    μₗ_naturality_right X {_ _} f := natural_obj i I X f
    μₗ_associativity X Y m := by
      let e := (unmopFunctor _ ⋙ (rightExactModuleFunctor B N N k).ι ⋙ ModuleFunctor.forget ⋙
        (CategoryTheory.evaluation N N).obj ((J).obj m)).mapIso (mul i I X Y)
      change (v₀ (X ⊗ Y) m).hom ≫ (J).map (𝟙 _) = (e.inv ≫ 𝟙 _) ≫ _
      rw [CategoryTheory.Functor.map_id,Category.comp_id,Category.comp_id]
      apply (cancel_epi e.hom).mp
      rw [e.hom_inv_id_assoc]
      exact mul_app i I X Y m
    μₗ_unitality m := by
      let e := (unmopFunctor _ ⋙ (rightExactModuleFunctor B N N k).ι ⋙ ModuleFunctor.forget ⋙
        (CategoryTheory.evaluation N N).obj ((J).obj m)).mapIso (unit i I)
      change e.inv ≫ 𝟙 _ = _ ≫ (J).map (𝟙 _)
      apply (cancel_epi e.hom).mp
      rw [e.hom_inv_id_assoc,CategoryTheory.Functor.map_id,Category.comp_id]
      exact (unit_app i I m).symm }
  let (X : D) (m : M) : IsIso (μₗ (J) X m) := inferInstanceAs (IsIso (v₀ X m).hom)
  exact ModuleInternalHom.leftLinearOfIsIso (J)

end CatLib.ExtensionLift
