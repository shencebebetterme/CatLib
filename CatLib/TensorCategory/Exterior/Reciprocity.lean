/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:05:37 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.First
public import CatLib.TensorCategory.Exterior.Induction
public import CatLib.CategoryTheory.Homological.Relative.ChangeUnit
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The Hom formulas for induction between braided algebra modules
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

variable (W : LeftActionModules C B) (P : LeftActionModules C (A ⊗ B))

theorem unit_app :
    ((adjunction A B).unit.app W).f = (λ_ W.A).inv ≫ η[A] ▷ W.A := by
  change ((Bar.transportedAdjunction (R).adj (pair A B) (forgetPair A B)).unit.app W).f = _
  rw [Bar.transported_unit, Monad.adj_unit]
  exact comp_id _

/-- Restrict along the inclusion of the free generator. -/
theorem homEquiv_apply (f : (induction A B).obj W ⟶ P) :
    ((adjunction A B).homEquiv W P f).f = ((λ_ W.A).inv ≫ η[A] ▷ W.A) ≫ f.f := by
  rw [Adjunction.homEquiv_apply, Monad.Algebra.comp_f, unit_app, forget_map]

omit [Abelian C] [MonoidalPreadditive C] [RigidCategory C] in
private theorem action_induced :
    ((restrict A B).obj ((induction A B).obj W)).a = (leftActionMonad C A).μ.app W.A :=
  restrict_pair_action A B ((R).free.obj W)

/-- Extend by the action restricted to `A`. -/
theorem homEquiv_symm (g : W ⟶ (forget A B).obj P) :
    (((adjunction A B).homEquiv W P).symm g).f =
      A ◁ g.f ≫ ((ρ_ A).inv ≫ A ◁ η[B]) ▷ P.A ≫ P.a := by
  obtain ⟨f, rfl⟩ := ((adjunction A B).homEquiv W P).surjective g
  rw [Equiv.symm_apply_apply, homEquiv_apply, ← restrict_action]
  let T' := leftActionMonad C A
  have e : T'.map f.f ≫ ((restrict A B).obj P).a = T'.μ.app W.A ≫ f.f := by
    have d := ((restrict A B).map f).h
    rw [action_induced] at d
    exact d
  change f.f = T'.map (T'.η.app W.A ≫ f.f) ≫ ((restrict A B).obj P).a
  rw [Functor.map_comp, assoc, e]
  exact (T'.right_unit_assoc W.A f.f).symm

end LeftActionModules.Braided

end CatLib
