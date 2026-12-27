/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:21:16 +08:00
-/
module

public import CatLib.OperatorAlgebra.FiniteTrace.MatrixRepresentation
public import CatLib.OperatorAlgebra.VonNeumann.FiniteFactor.Basic

/-! # Positive traces on finite-dimensional operator algebras -/

@[expose] public section
open scoped ComplexOrder ComplexConjugate

namespace CatLib.FiniteTrace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {τ : A →ₗ[ℂ] ℂ}

/-- The unnormalized positivity condition is equivalent to the positivity part
of the faithful tracial state condition. -/
theorem isFaithfulTracialState_iff :
    τ.IsFaithfulTracialState ↔ τ 1 = 1 ∧ (∀ x, τ (star x) = conj (τ x)) ∧ IsPosTrace τ := by
  constructor
  · rintro ⟨h1, ht, hs, hp⟩
    refine ⟨h1, hs, ht, fun x hx => ?_⟩
    obtain ⟨hr, hi⟩ := Complex.pos_iff.mp (hp x hx)
    exact ⟨_, hr, Complex.ext rfl hi.symm⟩
  rintro ⟨h1, hs, ht⟩
  refine ⟨h1, ht.map_mul_comm, hs, fun x hx => ?_⟩
  obtain ⟨r, hr, he⟩ := ht.pos x hx
  rw [he, Complex.pos_iff]
  exact ⟨hr, rfl⟩

/-- For an algebra of bounded operators, the two formulations of Murray–von Neumann
equivalence differ only in whether the partial isometry is a subtype element. -/
theorem projEquiv_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : StarSubalgebra ℂ (H →L[ℂ] H)} {p q : B} :
    ProjEquiv p q ↔ VonNeumannAlgebra.ProjEquiv B p q := by
  constructor
  · rintro ⟨v, hp, hq⟩
    exact ⟨v, v.property, congrArg Subtype.val hp, congrArg Subtype.val hq⟩
  rintro ⟨v, hv, hp, hq⟩
  exact ⟨⟨v, hv⟩, Subtype.ext hp, Subtype.ext hq⟩

end CatLib.FiniteTrace
