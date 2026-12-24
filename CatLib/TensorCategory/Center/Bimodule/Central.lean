/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:42:28 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Equivalence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # One-sided faithful flatness for a central algebra unit

An isomorphism between the two tensor translations that interchanges
the unit insertions suffices. It need not respect multiplication.
In particular, every algebra in a braided base qualifies.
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

open MonObj

variable (A)
variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] in
theorem middle_of_central (d : tensorLeft A ≅ tensorRight A)
    (u : ∀ X, insertLeft A X ≫ d.hom.app X = insert A X) : MiddleMono A := by
  intro X Y
  have e : insertLeft A (X ⊗ Y) ≫ (α_ A X Y).inv ≫ d.hom.app X ▷ Y ≫
      (α_ X A Y).hom = X ◁ insertLeft A Y := by
    rw [← insert_tensor (A := A) Y X, assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, u]
    unfold insertLeft Frobenius.Hochschild.insert
    monoidal
  rw [← e]
  infer_instance

/-- One-sided descent for an algebra whose underlying pointed
object has a specified central crossing. -/
def centralEquivalence (d : tensorLeft A ≅ tensorRight A)
    (u : ∀ X, insertLeft A X ≫ d.hom.app X = insert A X) :
    BraidedEquivalence (Center C) (Center (Modules A)) := by
  let : PreservesLimitsOfShape WalkingParallelPair (tensorRight A) :=
    preservesLimitsOfShape_of_natIso d
  let := reflectsIsomorphisms_of_iso d
  exact equivalence A (middle_of_central A d u)

/-- In a braided category only left faithful flatness is needed.
No commutativity condition on the algebra is imposed. -/
def braidedBaseEquivalence [BraidedCategory C] :
    BraidedEquivalence (Center C) (Center (Modules A)) := by
  let d := BraidedCategory.tensorLeftIsoTensorRight A
  let : PreservesLimitsOfShape WalkingParallelPair (tensorRight A) :=
    preservesLimitsOfShape_of_natIso d
  let := reflectsIsomorphisms_of_iso d
  exact equivalence A (middle_of_braided A)

end CatLib.BimoduleCenter
