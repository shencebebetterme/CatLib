/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:18:26 +08:00
-/
import CatLib.FusionCategory.Grading.Obstruction
import CatLib.FusionCategory.Grading.CocycleTwist
import CatLib.GroupTheory.ParityCocycle

/-! # Categorical clients for the fourth obstruction and cocycle twisting -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
open scoped Classical
universe u

section Obstruction
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {H B : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
  [Category.{u} B] [FusionCategory k B] {A : TensorReassociation H}
  {D : A.GradedStructure k G} (S : D.ExtensionData B)
  {M : Type*} [Category* M] [MonoidalCategory M] [MonoidalLeftAction M H]
  (P : D.ModulePresentation M)

example : P.obstruction₄ = 0 ↔ ∃ a, Nonempty (D.FusionRealization a) :=
  P.obstruction₄_eq_zero_iff_realizable S

example (h : P.obstruction₄ = 0) : FusionCategory k (P.extension S h).Total :=
  inferInstance

example (h : P.obstruction₄ = 0) : B ≌ (P.extension S h).grading.Component 1 :=
  S.marking (P.correctionOfVanishing h)

example (h : P.obstruction₄ = 0) : (S.marking (P.correctionOfVanishing h)).functor.Monoidal :=
  inferInstance

example (j l r : D.Correction) (e : P.hasDefect.coordinate j l = P.hasDefect.coordinate j r) :
    (S.system l).grading.GradedEquivalence (S.system r).grading :=
  S.equivalenceOfCoordinateEq P.hasDefect j l r e

end Obstruction

section Twist
variable {k : Type} [Field k] [IsAlgClosed k] {C : Type 1} [Category.{0} C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
  (γ : FusionGrading k C (Multiplicative (ZMod 2))) (hf : γ.IsFaithful)

/-- Change the associator on three odd objects by `-1` and obtain a fusion category. -/
example : FusionCategory k (γ.twistSystem hf (parityAssociator_isCocycle (-1 : kˣ) (by simp))).Total :=
  inferInstance

example : (γ.twist hf (parityAssociator_isCocycle (-1 : kˣ) (by simp))).IsFaithful :=
  γ.twist_faithful hf _

end Twist

open CatLib.TensorReassociation.GradedStructure
#print axioms ExtensionData.correction_unit
#print axioms ExtensionData.system
#print axioms ExtensionData.marking
#print axioms ExtensionData.realization
#print axioms ExtensionData.realizable_iff
#print axioms ModulePresentation.obstruction₄_eq_zero_iff_realizable
#print axioms ModulePresentation.extension
#print axioms ExtensionData.coordinate_eq_iff
#print axioms ExtensionData.ScalarEquivalence.extend
#print axioms FusionGrading.twist_associator
#print axioms FusionGrading.twist_faithful
#print axioms FusionGrading.twistEquivalence
