/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:52:45 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Projective
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
public import CatLib.CategoryTheory.Homological.Relative.MapResolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Exterior action on allowable resolutions

The forgetful functor detects exactness. The witnesses to
allowability are the images of the original splitting maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C N]
namespace LeftActionModules
attribute [local instance] rightAction
variable {A : C} [MonObj A] {m n : N} {H : C}
  {L L' K K' : LeftActionModules C A}
variable [Abelian C] [Abelian N]
  [MonoidalPreadditive C] [RigidCategory C]
  [(actionLeft N A).Additive] [PreservesFiniteColimits (actionLeft N A)]
  [PreservesFiniteLimits (actionRight C m)]
  [PreservesFiniteColimits (actionRight C m)]

omit [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
    [PreservesFiniteColimits (actionRight C m)] in
theorem exterior_preservesLimits : PreservesFiniteLimits (exteriorAt A m) := by
  let U := (leftActionMonad C A).forget
  let V := (leftActionMonad N A).forget
  have : PreservesFiniteLimits (exteriorAt A m ⋙ V) :=
    inferInstanceAs (PreservesFiniteLimits (U ⋙ actionRight C m))
  exact preservesFiniteLimits_of_reflects_of_preserves _ V

omit [MonoidalPreadditive C] [PreservesFiniteLimits (actionRight C m)] in
theorem exterior_preservesColimits : PreservesFiniteColimits (exteriorAt A m) := by
  let U := (leftActionMonad C A).forget
  let V := (leftActionMonad N A).forget
  have : PreservesFiniteColimits (exteriorAt A m ⋙ V) :=
    inferInstanceAs (PreservesFiniteColimits (U ⋙ actionRight C m))
  exact preservesFiniteColimits_of_reflects_of_preserves _ V

attribute [local instance] exterior_preservesLimits exterior_preservesColimits

/-- FGS (34) for an arbitrary allowable projective resolution. -/
theorem exterior_resolves {P : Augmented (LeftActionModules C A)}
    (h : P.Resolves (leftActionMonad C A).forget) :
    (P.map (exteriorAt A m)).Resolves (leftActionMonad N A).forget :=
  h.map (fun _ => exterior_projective m) (fun _ _ _ => exterior_allowable m)

end LeftActionModules

end CatLib
