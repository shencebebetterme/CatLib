/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:22:23 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Middle
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Presenting a central bimodule by a central object

The presentation records a map of generators, their free right action
and the crossing equation on those generators. The free left action is
then forced by the crossing at the regular bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- A central object generates a central bimodule under the right action,
and its half-braiding induces the given crossing after balancing. -/
structure Presents (Z : Center C) (P : Center (Modules A)) (i : Z.1 ⟶ P.1.X) : Prop where
  free : IsIso (rightLift P.1 i)
  crossing (N : Modules A) :
    front P.1 i N ≫ swap P N = (Z.2.β N.X).hom ≫ back P.1 i N

namespace Presents
variable {Z : Center C} {P : Center (Modules A)} {i : Z.1 ⟶ P.1.X}
  (h : Presents Z P i)
include h

/-- Test the crossing on the regular bimodule. -/
@[reassoc] theorem at_algebra :
    rightLift P.1 i = (Z.2.β A).hom ≫ leftLift A P.1 i := by
  have e := h.crossing (𝟙_ (Modules A)) =≫ (λ_ P.1).hom.hom
  simp only [front, back, assoc, swap_unit, q_right, q_left] at e
  exact e

theorem free_left : IsIso (leftLift A P.1 i) := by
  rw [show leftLift A P.1 i = (Z.2.β A).inv ≫ rightLift P.1 i by
    rw [h.at_algebra, Iso.inv_hom_id_assoc]]
  let := h.free
  infer_instance

/-- The test on free bimodules is determined by the original crossing. -/
@[reassoc] theorem on_test (X : C) :
    i ▷ X ≫ test P X =
      (Z.2.β X).hom ≫ X ◁ i ≫ insertLeft A (X ⊗ P.1.X) := by
  let j := freeBimodUnit A X
  apply (cancel_mono (evaluate P.1 j)).mp
  rw [assoc, test_eval, ← whisker_exchange_assoc, assoc, assoc, evaluate_insert,
    whisker_exchange_assoc j i]
  have e := Z.1 ◁ j ≫= h.crossing (freeBimod A X)
  rw [Z.2.naturality_assoc] at e
  simp only [front, back, assoc] at e
  exact e

end Presents

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]
variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]
variable (P : Center (Modules A))

/-- Recover a central object from the coinvariants and their crossings. -/
def descend (h : MiddleMono A) : Center C :=
  ⟨fixed P, {
    β := fun X => asIso (recovered P X)
    naturality := fun f => recovered_natural P f
    monoidal := fun X Y => recovered_product P X Y (h X (Y ⊗ P.1.X)) }⟩

theorem descent_presents (h : MiddleMono A) : Presents (descend P h) P (inclusion P) where
  free := fixed_right P
  crossing := recovered_swap P

end CatLib.BimoduleCenter
