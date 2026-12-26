/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:14:05 +08:00
-/
import CatLib.FusionCategory.Finiteness.Categorifications

/-! # Standalone client for Ocneanu finiteness with and without a marking -/

open CategoryTheory CatLib CatLib.Categorification
universe u v

variable {I : Type*} {R : Type*} [Ring R] (B : BasedRingData I R)
    (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

example : Finite (Quotient (realizationSetoid.{u,v} B k)) :=
  finite_categorifications B k

example : Finite (Quotient (modelSetoid.{u,v} B k)) :=
  finite_based_classes B k

example {J : Type*} {X : J → Type u}
    [∀ i, Category.{v} (X i)] [∀ i, FusionCategory k (X i)]
    (F : ∀ i, Categorification B k (X i)) :
    ∃ T : Finset J, ∀ i, ∃ j ∈ T, (F j).BasedEquivalent (F i) :=
  finite_family F

#print axioms CatLib.Categorification.infinitesimallyRigid
#print axioms CatLib.Categorification.finite_family
#print axioms CatLib.Categorification.finite_based_classes
#print axioms CatLib.Categorification.finite_categorifications
