/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:51:58 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.InternalModules
public import CatLib.CategoryTheory.Homological.Relative.Retracts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Free modules under the exterior action

Faitg, Gainutdinov and Schweigert, Lemma 3.8. This argument uses
the action associator and works over an arbitrary module category.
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

/-- The action associator intertwines the free actions. -/
def exteriorFree (X : C) (m : N) :
    (exteriorAt A m).obj ((leftActionMonad C A).free.obj X) ≅
      (leftActionMonad N A).free.obj (X ⊙ₗ m) :=
  exteriorBalance A (regular A) X m

theorem exterior_projective (m : N)
    (h : IsProjectiveRelativeTo (leftActionMonad C A).forget L) :
    IsProjectiveRelativeTo (leftActionMonad N A).forget ((exteriorAt A m).obj L) := by
  obtain ⟨X, ⟨r⟩⟩ := (IsProjectiveRelativeTo.iff_retract_free (leftActionMonad C A).adj).mp h
  have p := Bar.projective_free (leftActionMonad N A).adj (X ⊙ₗ m)
  exact (p.of_iso (exteriorFree X m).symm).of_retract (r.map (exteriorAt A m))

theorem exterior_allowable (m : N) {f : L ⟶ K}
    (h : Allowable (leftActionMonad C A).forget f) :
    Allowable (leftActionMonad N A).forget ((exteriorAt A m).map f) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(actionRight C m).map s, ?_⟩
  simpa only [Functor.map_comp] using! congrArg (actionRight C m).map hs

end LeftActionModules

end CatLib
