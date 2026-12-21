/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:42:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeFamilyInterchange
public import CatLib.TensorCategory.Module.ExteriorComposition

/-! # The parameter action and exactness of the balanced family -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "G" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "R" => T.secondEnd
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

open DualModuleCategory RightExactModuleFunctor
local notation "U" => RightExactModuleFunctor B M P k
local notation "L" => T.balancedFamily F

local notation "D" => DualModuleCategory C N k

/-- The parameter action on the family is the restriction of
postcomposition along the canonical second embedding. -/
@[instance_reducible] def familyPostLinear :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := T.secondMonoidal F
    letI := RestrictAction.action (reversedFunctor (T.secondLift F)) (U)
    (L).LeftLinear D := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := T.secondMonoidal F
  let := RestrictAction.action (reversedFunctor (T.secondLift F)) (U)
  let e (X : D) (n : N) : X ⊙ₗ (L).obj n ≅ (L).obj (X ⊙ₗ n) :=
    (T.familySecond F X.unmop).app n
  let : (L).LaxLeftLinear D := {
    μₗ := fun X n => (e X n).hom
    μₗ_naturality_left := fun {X Y} a n => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      exact T.second_map a.unmop m n
    μₗ_naturality_right := fun X {_ _} a => (T.familySecond F X.unmop).hom.naturality a
    μₗ_associativity := fun X Y n => by
      rw [← Iso.inv_comp_eq,← Category.assoc]
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change ((𝟙 _ ≫ (μ (R) Y.unmop X.unmop).app ((J).obj (m,n))) ≫
        (T.secondIso (Y.unmop ⊗ X.unmop) m n).hom) ≫ (J).map (𝟙 _) = _
      erw [Category.id_comp,CategoryTheory.Functor.map_id,Category.comp_id]
      exact T.secondTensor_app Y.unmop X.unmop m n
    μₗ_unitality := fun n => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change (η (R)).app ((J).obj (m,n)) ≫ 𝟙 _ =
        (T.secondIso (𝟙_ (H)) m n).hom ≫ (J).map (𝟙 _)
      erw [Category.comp_id,CategoryTheory.Functor.map_id,Category.comp_id]
      exact T.secondUnit_app m n }
  let (X : D) (n : N) : IsIso (μₗ (L) X n) := inferInstanceAs (IsIso (e X n).hom)
  exact ModuleInternalHom.leftLinearOfIsIso (L)

end CatLib.RelativeDeligneTensorProduct

namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category.{v} B]
    [MonoidalCategory C] [FiniteTensorCategory k B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [FiniteAbelianCategory k M] [FiniteAbelianCategory k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]

/-- Right exactness in the second variable can be tested by evaluating
the family at the projective separator of the exact first module. -/
theorem family_rightExact
    (lm : letI := RestrictAction.action F M; LinearModuleCategory B M k)
    (lp : letI := T.firstAction F; LinearModuleCategory B P k)
    (ex : letI := RestrictAction.action F M; IsExactModuleAction B M) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := lm
    letI := lp
    letI := RightExactModuleFunctor.abelian k B M P
    rightExactLinear k N (RightExactModuleFunctor B M P k) (T.balancedFamily F) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := lm
  let := lp
  exact MixedRankOne.check_rightExact ex (T.balancedFamily F) T.tensor.property.2

end CatLib.RelativeDeligneTensorProduct
