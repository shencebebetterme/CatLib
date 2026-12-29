/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:02:35 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HighestWeight.RepresentationRing
import Mathlib.Analysis.Complex.Polynomial.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.FiniteTypeOne CatLib.GrothendieckRing
attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section
universe u

section Generic

variable {k I : Type u} [Field k] (D : Datum k I) (hq : ¬ IsOfFinOrder D.q)

example (X Y : FiniteTypeOne D) :
    characterRingHom hq (of (X ⊗ Y)) = formalCharacter hq X * formalCharacter hq Y := by
  rw [of_tensor, map_mul, characterRingHom_of, characterRingHom_of]

example (S : ShortComplex (FiniteTypeOne D)) (h : S.ShortExact) :
    formalCharacter hq S.X₂ = formalCharacter hq S.X₁ + formalCharacter hq S.X₃ := by
  simpa using congrArg (characterRingHom hq) (of_shortExact S h)

end Generic

section Complex

variable {I : Type} [Fintype I] (D : Datum ℂ I) (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q)

example : GrothendieckRing (FiniteTypeOne D) ≃+* D.weylInvariants :=
  characterRingEquiv hq hD two_ne_zero

example (x : {x : I → ℤ // 0 ≤ x}) :
    (characterRingEquiv hq hD two_ne_zero (of (highestObject hq hD x))).val =
      D.weylCharacter x.val := by
  rw [characterRingEquiv_apply, characterRingHom_of, formalCharacter_highestObject]

example (X : FiniteTypeOne D) :
    letI := FiniteTypeOne.abelian D hq
    ∃ (n : ℕ) (z : Fin n → {x : I → ℤ // 0 ≤ x}),
      Nonempty (X ≅ ⨁ fun j => highestObject hq hD (z j)) :=
  exists_decomposition hq hD two_ne_zero X

include hD hq in
example (x y z : {x : I → ℤ // 0 ≤ x}) :
    0 ≤ (D.weylAlternant (x.val + D.rho) * D.weylCharacter y.val).coeff (z.val + D.rho) := by
  rw [← tensor_multiplicity hq hD two_ne_zero, ← of_tensor]
  exact highestBasis_repr_nonneg hq hD two_ne_zero _ _

example (x : {x : I → ℤ // 0 ≤ x}) :
    (highestBasis hq hD two_ne_zero).repr (of (highestObject hq hD x)) x = 1 := by
  rw [← highestBasis_apply hq hD two_ne_zero x, Module.Basis.repr_self, Finsupp.single_eq_same]

include hD hq in
example (X Y : FiniteTypeOne D) (h : formalCharacter hq X = formalCharacter hq Y) :
    of X = of Y := by
  apply characterRingHom_injective hq hD two_ne_zero
  simpa using h

end Complex
