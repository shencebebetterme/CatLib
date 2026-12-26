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

section Map
variable [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]
variable {D : Type*} [Category* D] [Abelian D] [∀ X : D, IsArtinianObject X]
    [∀ X : D, IsNoetherianObject X]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Compute the composition multiplicities under an additive functor using only
its values on simple objects. No exactness of the functor is needed. -/
theorem IsFiniteSemisimple.compositionMultiplicity_map [Fintype (SimpleClass C)]
    {X : C} (hX : IsFiniteSemisimple X) (F : C ⥤ D) [F.Additive] (t : SimpleClass D) :
    compositionMultiplicity (F.obj X) t =
      ∑ s : SimpleClass C, compositionMultiplicity X s * compositionMultiplicity (F.obj s.rep) t := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := hX
  rw [compositionMultiplicity_congr (F.mapIso e ≪≫ F.mapBiproduct f), compositionMultiplicity_biproduct,
    ← Finset.sum_fiberwise Finset.univ (fun i => SimpleClass.of (f i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [compositionMultiplicity_eq_card e, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.1 hi).2, compositionMultiplicity_congr (F.mapIso (SimpleClass.repOfIso (f i)))]
  rfl

end Map

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]

/-- Use the chain conditions of a locally finite category to read the multiplicity. -/
abbrev LocallyFinite.multiplicity (X : C) (s : SimpleClass C) : ℕ :=
  letI := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isArtinianObject
  letI := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isNoetherianObject
  compositionMultiplicity X s

attribute [local instance] Abelian.hasFiniteBiproducts

theorem LocallyFinite.multiplicity_congr {X Y : C} (e : X ≅ Y) :
    LocallyFinite.multiplicity k X = LocallyFinite.multiplicity k Y := by
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isArtinianObject
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isNoetherianObject
  exact compositionMultiplicity_congr e

open scoped Classical in
theorem LocallyFinite.multiplicity_simple (X : C) [Simple X] (s : SimpleClass C) :
    LocallyFinite.multiplicity k X s = if SimpleClass.of X = s then 1 else 0 := by
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isArtinianObject
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isNoetherianObject
  exact compositionMultiplicity_simple X s

theorem IsFiniteSemisimple.multiplicity_map [Fintype (SimpleClass C)]
    {D : Type*} [Category* D] [Abelian D] [Linear k D] [LocallyFinite k D]
    {X : C} (hX : IsFiniteSemisimple X) (F : C ⥤ D) [F.Additive] (t : SimpleClass D) :
    LocallyFinite.multiplicity k (F.obj X) t =
      ∑ s : SimpleClass C, LocallyFinite.multiplicity k X s * LocallyFinite.multiplicity k (F.obj s.rep) t := by
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isArtinianObject
  let := fun Z : C => (LocallyFinite.finite_length (k := k) Z).isNoetherianObject
  let := fun Z : D => (LocallyFinite.finite_length (k := k) Z).isArtinianObject
  let := fun Z : D => (LocallyFinite.finite_length (k := k) Z).isNoetherianObject
  exact hX.compositionMultiplicity_map F t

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
