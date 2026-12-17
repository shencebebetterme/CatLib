/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:37:21 +08:00
-/
module

public import Mathlib.FieldTheory.Finite.Extension

/-! # Finite field extensions for cyclic subgroups of general linear groups

Mathlib's finite-field extension has the requested dimension and cardinality.
This formulation hides the prime characteristic and keeps the extension
in the smallest universe, even for a base field in a larger universe.
-/

public section
namespace CatLib.PSLPrime

/-- Choose an extension of a prescribed positive degree. -/
theorem exists_extension (F : Type*) [Field F] [Finite F] {d : ℕ} (hd : 0 < d) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = d ∧ Nat.card E = Nat.card F ^ d := by
  let := Fintype.ofFinite F
  obtain ⟨p, _, _, hp, _⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨hd.ne'⟩
  exact ⟨FiniteField.Extension F p d, inferInstance, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension F p d, FiniteField.natCard_extension F p d⟩

end CatLib.PSLPrime
