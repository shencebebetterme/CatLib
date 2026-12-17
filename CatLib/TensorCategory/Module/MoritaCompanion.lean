/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:10:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaRegularTarget
public import CatLib.TensorCategory.Module.MoritaYoneda
public import CatLib.TensorCategory.Module.PostcomposeEquivalence

/-! # The companion equivalence for Morita duality (EGNO 7.12.16)

For the reverse dual `D` and `Q = Fun_C(M,C)`, the comparison takes
`m : M` to the functor `Q → D` that sends `H` to `x ↦ H(x) ⊙ m`.
Its module structure is relative to the second tensor dual comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] (exactM : IsExactModuleAction C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "B" => RightExactModuleFunctor C M M k
local notation "U" => RightExactModuleFunctor D Q B k
local notation "W" => RightExactModuleFunctor D Q D k
local notation "A" => moritaSecondDual k C M

/-- Postcomposition by the canonical identification of the two tensor reversals. -/
def moritaCompanion :
    letI := reverseFiniteMultitensorOfExact k exactM
    M ⥤ W := by
  let := reverseFiniteMultitensorOfExact k exactM
  exact moritaYoneda k M exactM ⋙ postcompose Q (moritaRegularTargetExact k exactM)

local notation "J" => moritaCompanion k exactM

theorem moritaCompanion_obj (m : M) (H : Q) (x : M) :
    letI := reverseFiniteMultitensorOfExact k exactM
    (((J).obj m).obj.toFunctor.obj H).unmop.unmop.obj.toFunctor.obj x =
      H.obj.toFunctor.obj x ⊙ₗ m := rfl

/-- Faithfulness of `M` makes the comparison an equivalence of categories. -/
theorem moritaCompanion_isEquivalence (faithful : IsFaithfulModuleCategory C M) :
    (J).IsEquivalence := by
  let := reverseFiniteMultitensorOfExact k exactM
  let := moritaYoneda_isEquivalence k M exactM exactM faithful
  let : (moritaRegularTargetExact k exactM).obj.toFunctor.IsEquivalence :=
    (moritaRegularTarget k C M).isEquivalence
  let := postcompose_isEquivalence Q (moritaRegularTargetExact k exactM)
  unfold moritaCompanion
  infer_instance

/-- On morphisms the comparison applies the original action pointwise,
so it is linear in the module object as well. -/
theorem moritaCompanion_mapLinear :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
    letI := regularLinearModuleCategory (C := D) k
    (J).Linear k := by
  let := reverseFiniteMultitensorOfExact k exactM
  let : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
  let := regularLinearModuleCategory (C := D) k
  constructor
  intro m n f r
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext H
  apply Quiver.Hom.unmop_inj
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext x
  exact (actionLeft M (H.obj.toFunctor.obj x)).map_smul r f

/-- Postcomposition commutes with precomposition, also after restricting
scalars along the tensor comparison. -/
@[instance_reducible] def moritaCompanion_linear :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := RestrictAction.action (A) W
    (J).LeftLinear C := by
  let := reverseFiniteMultitensorOfExact k exactM
  letI := RestrictAction.action (A) U
  letI := RestrictAction.action (A) W
  let Y : ModuleFunctor C M U :=
    { toFunctor := moritaYoneda k M exactM, linear := moritaYoneda_linear k M exactM }
  let T := RestrictAction.restrict (A)
    (equivariantPostcompose Q (moritaRegularTargetExact k exactM))
  exact (Y.comp T).linear

/-- At each pair of arguments the module comparison is the original action associator. -/
theorem moritaCompanion_μₗ_app (X : C) (m : M) (H : Q) (x : M) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := RestrictAction.action (A) W
    letI := moritaCompanion_linear k exactM
    ((μₗ (J) X m).hom.hom.app H).unmop.unmop.hom.hom.app x =
      (αₗ (H.obj.toFunctor.obj x) X m).hom := by
  change 𝟙 _ ≫ 𝟙 _ ≫ (αₗ (H.obj.toFunctor.obj x) X m).hom = _
  simp

/-- The companion gives an equivalence of module categories over `C`. -/
def moritaCompanionEquivalence (faithful : IsFaithfulModuleCategory C M) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := RestrictAction.action (A) W
    ModuleEquivalence C M W := by
  let := reverseFiniteMultitensorOfExact k exactM
  letI := RestrictAction.action (A) W
  exact { toFunctor := J
          linear := moritaCompanion_linear k exactM
          isEquivalence := moritaCompanion_isEquivalence k exactM faithful }

end CatLib.DualModuleCategory
