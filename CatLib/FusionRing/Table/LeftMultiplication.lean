/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:17:29 +08:00
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Logic.Function.Conjugate

/-! # Commuting left multiplications -/
@[expose] public section
namespace CatLib

/-- Lemma 6.1 of the rank-four paper. A two-sided unit suffices for the
operator criterion. Apply the commutation identity at the unit to recover
commutativity, and then use it at an arbitrary element for associativity. -/
theorem leftMultiplications_commute_iff {M : Type*} [MulOneClass M] :
    (∀ x y : M, Function.Commute (x * ·) (y * ·)) ↔
      (∀ x y z : M, (x*y)*z=x*(y*z)) ∧ (∀ x y : M, x*y=y*x) := by
  constructor
  · intro h
    have comm (x y : M) : x*y=y*x := by simpa using h x y 1
    exact ⟨fun x y z => (comm _ _).trans ((h z x y).trans (congrArg (x * ·) (comm _ _))),comm⟩
  · rintro ⟨assoc,comm⟩ x y z
    change x*(y*z)=y*(x*z)
    rw [←assoc,comm x y,assoc]

end CatLib
