/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:06:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaComposition
public import CatLib.TensorCategory.Module.RegularDual
public import CatLib.TensorCategory.Module.MoritaEquivalence

/-! # The tensor comparison with the second Morita dual (EGNO 7.12.16)

Write `D` for the reversed dual of `M` and `Q = Fun_C(M,C)`. Postcomposition
by right tensoring with `X` is a `D`-module endofunctor of `Q`. In diagrammatic
composition order these functors multiply in the original order of `C`.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

/-- The regular module category is projectively exact by rigidity. -/
theorem regularExactModuleAction (C : Type*) [Category* C] [MonoidalCategory C]
    [RigidCategory C] : IsExactModuleAction C C :=
  fun P _ X => projective_tensor_right P X

namespace ModuleFunctor

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

instance regularExactAction_monoidal : (regularExactAction k C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := regularUnitIso k C
    μIso := regularTensorIso k C
    μIso_hom_natural_left := by
      intro X Y f Z
      apply ObjectProperty.hom_ext
      exact μ_natural_left (regularAction C C) f Z
    μIso_hom_natural_right := by
      intro X Y Z f
      apply ObjectProperty.hom_ext
      exact μ_natural_right (regularAction C C) Z f
    associativity := by
      intro X Y Z
      apply ObjectProperty.hom_ext
      exact associativity (regularAction C C) X Y Z
    left_unitality := by
      intro X
      apply ObjectProperty.hom_ext
      exact left_unitality (regularAction C C) X
    right_unitality := by
      intro X
      apply ObjectProperty.hom_ext
      exact right_unitality (regularAction C C) X }

end ModuleFunctor

namespace DualModuleCategory

attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

universe u v w
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "R" => RightExactModuleFunctor D Q Q k
local notation "L" => moritaHom k M (regularExactModuleAction C) (regularExactModuleAction C)

/-- The second Morita dual comparison sends `X` to `H ↦ (m ↦ H(m) ⊗ X)`. -/
def moritaSecondDual : C ⥤ (DualModuleCategory D Q k)ᴹᵒᵖ :=
  ModuleFunctor.regularExactAction k C ⋙ L ⋙ (mopMopEquivalence R).inverse

local notation "A" => moritaSecondDual k C M

instance moritaSecondDual_monoidal : (A).Monoidal := by
  unfold moritaSecondDual
  infer_instance

instance moritaSecondDual_additive : (A).Additive where
  map_add {_ _} f g := by
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    exact (tensorLeft (H.obj.toFunctor.obj m)).map_add (f := f) (g := g)

instance moritaSecondDual_linear : (A).Linear k where
  map_smul f r := by
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    exact (tensorLeft (H.obj.toFunctor.obj m)).map_smul r f

/-- The comparison is a tensor equivalence as soon as (7.36) is a local
equivalence on the endofunctors of the regular module. -/
theorem moritaSecondDual_isEquivalence_of_local (h : (L).IsEquivalence) :
    (A).IsEquivalence := by
  unfold moritaSecondDual
  infer_instance

/-- The faithful exact module category realizes the second tensor dual of
the Morita construction as the original tensor category. -/
theorem moritaSecondDual_isEquivalence (exactM : IsExactModuleAction C M)
    (faithful : IsFaithfulModuleCategory C M) : (A).IsEquivalence :=
  moritaSecondDual_isEquivalence_of_local k C M
    (moritaHom_isEquivalence k M exactM (regularExactModuleAction C) (regularExactModuleAction C)
      faithful)

@[simp] theorem moritaSecondDual_δ_app (X Y : C) (H : Q) (m : M) :
    (((δ (A) X Y).unmop.unmop.hom.hom.app H).hom.hom.app m) =
      (α_ (H.obj.toFunctor.obj m) X Y).inv := by
  change (α_ (H.obj.toFunctor.obj m) X Y).inv ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

@[simp] theorem moritaSecondDual_η_app (H : Q) (m : M) :
    (((η (A)).unmop.unmop.hom.hom.app H).hom.hom.app m) =
      (ρ_ (H.obj.toFunctor.obj m)).hom := by
  change (ρ_ (H.obj.toFunctor.obj m)).hom ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

end DualModuleCategory
end CatLib
