/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:46:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DirectedTangle
public import CatLib.FusionCategory.Frobenius.OrientedVacuum

/-! # Directed changes of simple label and the standard unit pairing -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory Contraction FusionCenter
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

variable (r : RibbonStructure C) (d : ∀ X : C, HasLeftDual X)

/-- An incoming atom X uses d X. Thus a label change must agree
with the prescribed pairings on both ends, up to the turn sign. -/
inductive Turns : Choices C where
  | move {A B e x y} : SignedMove A B e x y → Turns A B e.hom x y
  | cup {X Y : C} [Simple X] [Simple Y] (a : ExactPairing X Y) (b : ExactPairing Y X)
      (ha : d Y = @HasLeftDual.mk C _ _ Y X a) (hb : d X = @HasLeftDual.mk C _ _ X Y b) (h : Orientation.Compatible r a b) (x : Bool) :
      Turns .one (.prod (.strand X) (.strand Y)) a.coevaluation' () (x,!x)
  | cap {X Y : C} [Simple X] [Simple Y] (a : ExactPairing X Y) (b : ExactPairing Y X)
      (ha : d Y = @HasLeftDual.mk C _ _ Y X a) (hb : d X = @HasLeftDual.mk C _ _ X Y b) (h : Orientation.Compatible r a b) (x : Bool) :
      Turns (.prod (.strand X) (.strand Y)) .one b.evaluation' (x,!x) ()

end CatLib.Frobenius.Alexander

namespace CatLib.Frobenius.BraidCoordinates.Pairings
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules FusionTree
open Contraction Alexander
open scoped Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ) (q : Pairings P)

theorem line_inj : Function.Injective P.line := by
  intro i j e
  apply (labels P).injective
  change SimpleClass.of (P.line i) = SimpleClass.of (P.line j)
  exact SimpleClass.of_eq_iff.mpr ⟨eqToIso e⟩

theorem left_labels :
    ∃ d : ∀ X : P.Space, HasLeftDual X, ∀ i j (e : j = P.dual i),
      d (P.line i) = @HasLeftDual.mk P.Space _ _ (P.line i) (P.line j) (atDual P q j i (dual_eq P i j e)) := by
  let a (i : I) : HasLeftDual (P.line i) :=
    @HasLeftDual.mk P.Space _ _ _ (P.line (P.dual i)) (atDual P q (P.dual i) i (P.invol i).symm)
  let d (X : P.Space) : HasLeftDual X := if h : ∃ i, P.line i = X then
    h.choose_spec ▸ a h.choose else inferInstance
  refine ⟨d,?_⟩
  intro i j e
  subst j
  have h : ∃ j, P.line j = P.line i := ⟨i,rfl⟩
  change d (P.line i) = a i
  dsimp only [d]
  rw [dite_eq_left h]
  have he : ∀ (j : I) (hj : P.line j = P.line i), (hj ▸ a j : HasLeftDual (P.line i)) = a i := by
    intro j hj
    have := line_inj P hj
    subst j
    rfl
  exact he _ _

end CatLib.Frobenius.BraidCoordinates.Pairings
