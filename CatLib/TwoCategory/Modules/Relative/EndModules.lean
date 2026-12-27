/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:33:15 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndActions
public import CatLib.TensorCategory.Module.FiniteBimoduleCentralExact
public import CatLib.TensorCategory.Module.BalancedRightExact
public import CatLib.TensorCategory.Center.Finite

/-! # The endomorphism category as a finite module over either center

Orbit functors are right exact by evaluation on the original module.
Rigidity of the acting center gives exactness, with no rigidity assumption
on the endomorphism category.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd monoidalOppositeLeftAction
  endLeftAction endRightAction FiniteMultitensorCategory.reverseTensor
  CentralEnd.finiteMultitensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe v u
variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{u,v} k C D)

theorem endLeftLinear : LinearModuleCategory (Center C) M.endCat k := by
  have h (F : M.endCat) : IsRightExactLinear k (actionRight (Center C) F) := by
    apply M.rightExactLinear_of_evaluation
    intro m
    let X := (M.eval m).obj F
    let : (actionRight C X).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.leftAt X).1
    let L := Center.forget C ⋙ actionRight C X
    exact ⟨inferInstanceAs L.Additive, inferInstanceAs (L.Linear k),
      inferInstanceAs (PreservesFiniteColimits L)⟩
  let (F : M.endCat) : (actionRight (Center C) F).Linear k := (h F).2.1
  let (F : M.endCat) : PreservesFiniteColimits (actionRight (Center C) F) := (h F).2.2
  let (X : Center C) : (actionLeft M.endCat X).Linear k :=
    inferInstanceAs ((tensorLeft (M.centerLeft.obj X).1).Linear k)
  exact LinearModuleCategory.ofRightExact (Center C) M.endCat k

theorem endRightLinear : LinearModuleCategory (Center D)ᴹᵒᵖ M.endCat k := by
  have h (F : M.endCat) : IsRightExactLinear k (actionRight (Center D)ᴹᵒᵖ F) := by
    apply M.rightExactLinear_of_evaluation
    intro m
    let A := MonoidalRightAction.actionLeft D m
    let : (unmopFunctor (Center D)).IsEquivalence := inferInstanceAs (unmopEquiv (Center D)).functor.IsEquivalence
    let L := unmopFunctor (Center D) ⋙ Center.forget D ⋙ A ⋙ M.underlying.obj F
    let : A.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt m).1
    let : (M.underlying.obj F).Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (M.underlying_rightExact F).1
    let : A.Linear k := (M.rightAt m).2
    let : PreservesFiniteColimits A := (M.rightAt m).1
    let : (M.underlying.obj F).Linear k := (M.underlying_rightExact F).2
    let : PreservesFiniteColimits (M.underlying.obj F) := (M.underlying_rightExact F).1
    exact ⟨inferInstanceAs L.Additive, inferInstanceAs (L.Linear k),
      inferInstanceAs (PreservesFiniteColimits L)⟩
  let (F : M.endCat) : (actionRight (Center D)ᴹᵒᵖ F).Linear k := (h F).2.1
  let (F : M.endCat) : PreservesFiniteColimits (actionRight (Center D)ᴹᵒᵖ F) := (h F).2.2
  let (X : (Center D)ᴹᵒᵖ) : (actionLeft M.endCat X).Linear k :=
    inferInstanceAs ((tensorRight (M.centerRight.obj X.unmop).1).Linear k)
  exact LinearModuleCategory.ofRightExact (Center D)ᴹᵒᵖ M.endCat k

end CatLib.FiniteBimoduleCategory
