/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:12:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.SliceAction
public import CatLib.TensorCategory.Module.RelativeFamilyActions
public import CatLib.TensorCategory.Module.MoritaComposition

/-! # The coherent action by postcomposition on the balanced family -/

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
variable {k : Type*} [Field k] {C B : Type*} [Category.{v} C] [Category.{v} B]
    [MonoidalCategory C] [FiniteMultitensorCategory k B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [FiniteAbelianCategory k M] [FiniteAbelianCategory k P]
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


variable [RigidCategory C] [∀ X : Cᴹᵒᵖ, (actionLeft M X).Linear k]
    (lm : letI := RestrictAction.action F M; LinearModuleCategory B M k)
    (lp : letI := T.firstAction F; LinearModuleCategory B P k)
    (ep : letI := T.firstAction F; IsExactModuleAction B P)

/-- On the generating family the second lift followed by postcomposition
has the tautological action, with all comparisons C-linear. -/
def familySliceAction :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := T.secondMonoidal F
    letI := lm
    letI := lp
    letI := RightExactModuleFunctor.abelian k B M P
    SliceAction (translations F)
      (reversedFunctor (T.secondLift F) ⋙ reversedFunctor (moritaHom k M ep ep))
      (T.familyModule F) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := T.secondMonoidal F
  let := lm
  let := lp
  let := RightExactModuleFunctor.abelian k B M P
  let := RestrictAction.action (translations F) (U)
  refine {
    iso := fun X => T.familyInterchange F X.unmop
    natural := ?_
    unit := ?_
    tensor := ?_ }
  · intro X Y a n
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact T.second_map a.unmop m n
  · intro n
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change (𝟙 _ ≫ (ε (R)).app ((J).obj (m,n))) ≫ (T.secondIso (𝟙_ (H)) m n).hom = 𝟙 _
    rw [Category.id_comp, ← T.secondUnit_app]
    exact ((Functor.Monoidal.εIso (R)).hom_inv_id_app _)
  · intro X Y n
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change (𝟙 _ ≫ (μ (R) Y.unmop X.unmop).app ((J).obj (m,n))) ≫
      (T.secondIso (Y.unmop ⊗ X.unmop) m n).hom = _
    rw [Category.id_comp]
    exact T.secondTensor_app Y.unmop X.unmop m n

end CatLib.RelativeDeligneTensorProduct
