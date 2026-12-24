/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:37:33 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Equivalence
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Simple
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Faithful flatness in rigid categories

If the unit of the algebra is monic, tensoring on either side is
faithful. In a balanced rigid category this gives faithful flatness.
For a simple tensor unit it suffices that the algebra be nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

open MonObj
variable (A)

section Faithfulness

theorem faithful_left [∀ X : C, (tensorRight X).PreservesMonomorphisms]
    (h : Mono η[A]) : (tensorLeft A).Faithful where
  map_injective {X Y} f g e := by
    have : Mono (η[A] ▷ Y) := (tensorRight Y).map_mono η[A]
    have : Mono (insertLeft A Y) := by unfold insertLeft; infer_instance
    apply (cancel_mono (insertLeft A Y)).mp
    rw [← insertLeft_natural, ← insertLeft_natural, show A ◁ f = A ◁ g from e]

theorem faithful_right [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
    (h : Mono η[A]) : (tensorRight A).Faithful where
  map_injective {X Y} f g e := by
    have : Mono (Y ◁ η[A]) := (tensorLeft Y).map_mono η[A]
    have : Mono (insert A Y) := by unfold Frobenius.Hochschild.insert; infer_instance
    apply (cancel_mono (insert A Y)).mp
    rw [← insert_natural, ← insert_natural, show f ▷ A = g ▷ A from e]

/-- A nonzero algebra has monic unit if the tensor unit is simple. -/
theorem unit_mono_of_nonzero [Preadditive C] [MonoidalPreadditive C] [HasKernels C]
    [Simple (𝟙_ C)] (h : ¬ IsZero A) : Mono η[A] := by
  apply mono_of_nonzero_from_simple
  intro e
  apply h
  apply (IsZero.iff_id_eq_zero A).mpr
  have u := MonObj.one_mul A
  rw [e, MonoidalPreadditive.zero_whiskerRight, zero_comp] at u
  rw [← (λ_ A).inv_hom_id, ← u, comp_zero]

end Faithfulness

variable [RigidCategory C]

/-- In a rigid category it suffices that both tensor translations
reflect isomorphisms. -/
def rigidEquivalence [HasEqualizers C] [HasCoequalizers C]
    [(tensorLeft A).ReflectsIsomorphisms] [(tensorRight A).ReflectsIsomorphisms] :
    BraidedEquivalence (Center C) (Center (Modules A)) := by
  let (X : C) := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  let := (tensorRightAdjunction (ᘁA) A).isRightAdjoint
  exact equivalence A (middle_of_preserves A)

/-- For balanced rigid categories the monic unit criterion implies
all the assumptions on the algebra. -/
def monicEquivalence [CategoryTheory.Balanced C] [HasEqualizers C] [HasCoequalizers C]
    (h : Mono η[A]) : BraidedEquivalence (Center C) (Center (Modules A)) := by
  let (X : C) := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  let (X : C) := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  let := faithful_left A h
  let := faithful_right A h
  exact rigidEquivalence A

/-- In particular the center is unchanged on passage to bimodules
over any nonzero algebra in a tensor category with simple unit. -/
def nonzeroEquivalence [Abelian C] [MonoidalPreadditive C] [Simple (𝟙_ C)]
    (h : ¬ IsZero A) : BraidedEquivalence (Center C) (Center (Modules A)) :=
  monicEquivalence A (unit_mono_of_nonzero A h)

end CatLib.BimoduleCenter
