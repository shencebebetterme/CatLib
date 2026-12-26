/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.Multiplicity
public import CatLib.CategoryTheory.Abelian.Compatible
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Schur's lemma and composition multiplicities

For a finite semisimple object the composition multiplicities give its
Hom dimensions, with a correction by the dimensions of the simple
endomorphism algebras over an arbitrary field.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib

variable {C : Type*} [Category* C] [Abelian C]

theorem HasSimpleBiproduct.hasFiniteLength {X : C} (h : HasSimpleBiproduct X) :
    HasFiniteLength X :=
  ((hasSimpleBiproduct_iff X).mp h).hasFiniteLength

instance (priority := low) isArtinianObject_of_simple_biproducts [HasSimpleBiproducts C]
    (X : C) : IsArtinianObject X :=
  (HasSimpleBiproducts.decompose X).hasFiniteLength.isArtinianObject

instance (priority := low) isNoetherianObject_of_simple_biproducts [HasSimpleBiproducts C]
    (X : C) : IsNoetherianObject X :=
  (HasSimpleBiproducts.decompose X).hasFiniteLength.isNoetherianObject

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]

/-- Use the chain conditions of a locally finite category to read the multiplicity. -/
abbrev LocallyFinite.multiplicity (X : C) (s : SimpleClass C) : ℕ :=
  letI := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isArtinianObject
  letI := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isNoetherianObject
  compositionMultiplicity X s

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The endomorphism dimension factor is necessary over an arbitrary field. -/
theorem IsFiniteSemisimple.finrank_hom_eq_multiplicity_mul {X : C}
    (h : IsFiniteSemisimple X) (s : SimpleClass C) :
    Module.finrank k (s.rep ⟶ X) =
      LocallyFinite.multiplicity k X s * Module.finrank k (s.rep ⟶ s.rep) := by
  classical
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isArtinianObject
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isNoetherianObject
  obtain ⟨n, v, ⟨e⟩⟩ := h.exists_rep_decomposition
  rw [SimpleClass.finrank_hom_of_decomposition k v e, LocallyFinite.multiplicity,
    compositionMultiplicity_eq_card e]
  simp [Fintype.card_subtype]

/-- Over an algebraically closed field the endomorphism algebra has dimension one. -/
theorem IsFiniteSemisimple.multiplicity_eq_finrank_hom [IsAlgClosed k] {X : C}
    (h : IsFiniteSemisimple X) (s : SimpleClass C) :
    LocallyFinite.multiplicity k X s = Module.finrank k (s.rep ⟶ X) := by
  have := LocallyFinite.hom_finite (k := k) s.rep s.rep
  rw [h.finrank_hom_eq_multiplicity_mul k, finrank_endomorphism_simple_eq_one, mul_one]

end CatLib
