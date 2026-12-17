/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:43:18 +08:00
-/
import CatLib.FusionCategory.Morita.CentralAction

/-! # Center transport on equivalence classes of invertible bimodules -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite CatLib
open scoped MonoidalLeftAction MonoidalRightAction

universe u
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}

example [M.rightActionDual.IsEquivalence] (Z : Center C) (m : M.carrier) :
    Z.1 ⊙ₗ m ≅ m ⊙ᵣ (M.centralTransport.obj Z).1.unmop :=
  M.centralComparison.iso Z m

variable [IsAlgClosed k] [CharZero k]

example (h : M.HasInverse) (j : N.HasInverse)
    (T : BimoduleCategoryEquivalence C D M.carrier N.carrier) :
    ∃ i : h.centerEquivalence.equiv.functor ≅ j.centerEquivalence.equiv.functor, i.hom.IsMonoidal :=
  h.centerEquivalence_isomorphic j T

example (x : InvertibleBimoduleClass.{u+1,u} k C D) :
    Quotient (LinearBraidedEquivalence.setoid (k := k) (C := Center C) (D := Center D)) :=
  x.centerTransport

example (M : InvertibleBimoduleRepresentative.{u+1,u} k C C) :
    (InvertibleBimoduleClass.of M).centerAction =
      (BraidedAutEquivClass.of M.property.centerEquivalence)⁻¹ := rfl

example : (InvertibleBimoduleClass.regular k C).centerAction = 1 := by simp

#print axioms CentralTranslationComparison.pull
#print axioms CentralTranslationComparison.ofCenter
#print axioms CentralTranslationComparison.toCenter
#print axioms CentralTranslationComparison.unique
#print axioms FiniteSemisimpleBimoduleCategory.centralComparison
#print axioms FiniteSemisimpleBimoduleCategory.centralTransport_iso
#print axioms FiniteSemisimpleBimoduleCategory.HasInverse.centerEquivalence_isomorphic
#print axioms InvertibleBimoduleClass.centerTransport
#print axioms InvertibleBimoduleClass.centerAction
#print axioms InvertibleBimoduleClass.centerAction_regular
