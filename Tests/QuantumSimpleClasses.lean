/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:10:41 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HighestWeight.SimpleClasses
import Mathlib.Analysis.Complex.Polynomial.Basic

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.FiniteTypeOne CatLib.GrothendieckRing

noncomputable section

section ArbitraryField

universe u
variable {I k : Type u} [Field k] {D : Datum k I} (hq : ¬ IsOfFinOrder D.q)

include hq in
example : TensorCategory k (FiniteTypeOne D) := FiniteTypeOne.tensorCategory hq

variable [Fintype I] (hD : D.IsFiniteType)

example (x : {x : I → ℤ // 0 ≤ x}) : Simple (highestObject hq hD x) := inferInstance

example (x y : {x : I → ℤ // 0 ≤ x}) :
    SimpleClass.of (highestObject hq hD x) = SimpleClass.of (highestObject hq hD y) ↔ x = y := by
  rw [SimpleClass.of_eq_iff, highestObject_iso_iff]

end ArbitraryField

section Complex

variable {I : Type} [Fintype I] (D : Datum ℂ I) (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType)

include hq hD

example : {x : I → ℤ // 0 ≤ x} ≃ SimpleClass (FiniteTypeOne D) :=
  simpleClassEquiv hq hD two_ne_zero

example (x : I → ℤ) :
    0 ≤ x ↔ ∃ X : ObjectProperty.FullSubcategory (Simple : ObjectProperty (FiniteTypeOne D)),
      (letI := X.property; highestWeight hq hD two_ne_zero X.obj) = x :=
  (classifiedBy_highestWeight hq hD two_ne_zero).exists_iff x

#print axioms CatLib.QuantumGroup.FiniteTypeOne.classifiedBy_highestWeight

example (X Y : FiniteTypeOne D) : of X = of Y ↔ Nonempty (X ≅ Y) := by
  rw [← formalCharacter_eq_iff hq hD two_ne_zero, ← characterRingHom_of, ← characterRingHom_of,
    (characterRingHom_injective hq hD two_ne_zero).eq_iff]

example (X Y : FiniteTypeOne D) : Nonempty (X ⊗ Y ≅ Y ⊗ X) :=
  nonempty_tensor_iso hq hD two_ne_zero X Y

example (x y z : {x : I → ℤ // 0 ≤ x}) :
    (Module.finrank ℂ (highestObject hq hD z ⟶ highestObject hq hD x ⊗ highestObject hq hD y) : ℤ) =
      (D.weylAlternant (x.val + D.rho) * D.weylCharacter y.val).coeff (z.val + D.rho) :=
  finrank_hom_tensor hq hD two_ne_zero x y z

end Complex
