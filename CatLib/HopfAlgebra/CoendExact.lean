/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:16:03 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendComparison
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Exactness of the coend comparison (EGNO 1.10.1)

The underlying additive groups of the comparison functor are those of the
original fibers. Both the inclusion of finite rational modules and the
forgetful functor to additive groups reflect finite limits and colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
    [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

local notation "A" => WithConv (Coend F →ₗ[k] k)
/-- Forget the rational action on a comparison object. -/
abbrev forgetComparison : FiniteRightComodule k (Coend F) ⥤ AddCommGrpCat.{u} :=
  (finiteRational (WithConv.linearEquiv k (Coend F →ₗ[k] k))).ι ⋙
    forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}

/-- Forgetting the coend action recovers the underlying additive-group functor. -/
def comparisonForgetIso :
    comparison F ⋙ (forgetComparison F) ≅ F ⋙ forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp; rfl)

/-- Left exactness passes from the fibers to the comparison. -/
instance comparison_preservesFiniteLimits [PreservesFiniteLimits F] :
    PreservesFiniteLimits (comparison F) := by
  have : PreservesFiniteLimits (comparison F ⋙ (forgetComparison F)) :=
    preservesFiniteLimits_of_natIso (comparisonForgetIso F).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (comparison F) (forgetComparison F)

/-- Right exactness passes from the fibers to the comparison. -/
instance comparison_preservesFiniteColimits [PreservesFiniteColimits F] :
    PreservesFiniteColimits (comparison F) := by
  have : PreservesFiniteColimits (comparison F ⋙ (forgetComparison F)) :=
    preservesFiniteColimits_of_natIso (comparisonForgetIso F).symm
  exact preservesFiniteColimits_of_reflects_of_preserves (comparison F) (forgetComparison F)

end CatLib.MatrixCoefficient
