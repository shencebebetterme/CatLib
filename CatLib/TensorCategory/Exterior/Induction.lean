/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:03:09 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Equivalence
public import CatLib.TensorCategory.Exterior.Projective
public import CatLib.CategoryTheory.Homological.Relative.ChangePair
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The resolvent pair of FGS §3.2

The left adjoint to restriction is exterior product with the
regular module. Under this adjunction the exterior product of a
relative projective and an arbitrary module is relatively projective.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}
variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
variable (A B)
local notation "T" => leftActionMonad C (A ⊗ B)
local notation "S" => leftActionMonad C B
local notation "R" => leftActionMonad (LeftActionModules C B) A
local notation "j" => Adjunction.comp (Monad.adj S) (Monad.adj R)
attribute [local instance] rightAction

/-- Induction from `B` to `A ⊗ B`. -/
def induction : LeftActionModules C B ⥤ LeftActionModules C (A ⊗ B) :=
  (R).free ⋙ pair A B

omit [Abelian C] [MonoidalPreadditive C] [RigidCategory C] in
theorem induction_obj (W : LeftActionModules C B) :
    (induction A B).obj W = (product A B).obj (regular A, W) := rfl

omit [Abelian C] [MonoidalPreadditive C] [RigidCategory C] in
theorem induction_map (g : M ⟶ N) : ((induction A B).map g).f = A ◁ g.f := rfl

def adjunction : induction A B ⊣ forget A B :=
  Bar.transportedAdjunction (R).adj (pair A B) (forgetPair A B)

variable {A B}

/-- FGS Lemma 3.8. -/
theorem product_projective {P : LeftActionModules C A} (W : LeftActionModules C B)
    (h : IsProjectiveRelativeTo (leftActionMonad C A).forget P) :
    IsProjectiveRelativeTo (forget A B) ((product A B).obj (P,W)) :=
  Bar.map_projective (R).adj (pair A B) (forgetPair A B) (exterior_projective W h)

end LeftActionModules.Braided

end CatLib
