/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Presemisimple
public import CatLib.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
public import CatLib.TwoCategory.ObjectEquivalence
public import CatLib.TwoCategory.SummandInclusion
public import CatLib.TwoCategory.SimpleInclusion
/-
Objects of a presemisimple 2-category with a simple identity 1-morphism.
-/
public import CatLib.CategoryTheory.Bicategory.Presemisimple.DirectSum
public import CatLib.CategoryTheory.Bicategory.Presemisimple.Simple

@[expose] public section
/-!
# Objects with a simple identity

The identity bicone detects when a simple object is a single summand.
The converse comparison with representably fully faithful subobjects uses
the Schur condition only on endomorphisms of the target.
-/

universe w' w v u

namespace CategoryTheory

open Limits

/-- A simple finite direct sum projects isomorphically onto one of its summands. -/
theorem exists_isIso_π_of_simple {C : Type u} [Category.{v} C] [Preadditive C] {J : Type*}
    [Fintype J] {F : J → C} {b : Bicone F} (hb : b.IsBilimit) [Simple b.pt] :
    ∃ j, IsIso (b.π j) := by
  by_contra hc
  push Not at hc
  refine id_nonzero b.pt ((IsBilimit.total hb).symm.trans (Finset.sum_eq_zero fun j _ => ?_))
  have : Mono (b.ι j) := SplitMono.mono ⟨b.π j, bicone_ι_π_self b j⟩
  by_contra hj
  have : b.ι j ≠ 0 := fun h => hj (by rw [h, comp_zero])
  have := isIso_of_mono_of_nonzero this
  refine hc j ?_
  rw [show b.π j = inv (b.ι j) from IsIso.eq_inv_of_hom_inv_id (bicone_ι_π_self b j)]
  infer_instance

end CategoryTheory

namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]

/-- A simple object admitting a finite direct sum diagram is equivalent
to one of its summands. No assumptions on the summands are required. -/
theorem DirectSum.exists_equivalence_of_simple [LocallyAdditive B]
    {ι : Type*} [Fintype ι] {D : ι → B} {P : B} (p : DirectSum D P) [SimpleObject P] :
    ∃ i, Nonempty (Bicategory.Equivalence (D i) P) := by
  have : Simple p.identityBicone.pt := ‹SimpleObject P›
  obtain ⟨i, hi⟩ := exists_isIso_π_of_simple p.identityBilimit
  exact ⟨i, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (p.diagonal i).symm
    (asIso (p.identityBicone.π i)).symm⟩⟩

/-- A subobject-simple object has a nonzero summand, which must be an equivalence. -/
theorem HasSimpleDecompositions.simpleObject [IsLocallyAdditive B]
    (d : HasSimpleDecompositions B) {X : B} (h : Bicategory.IsSimple X) : SimpleObject X := by
  obtain ⟨n, D, hD, ⟨p⟩⟩ := d X
  have ne : Nonempty (Fin n) := by
    by_contra! hn
    exact h.1 ((IsLocallyAdditive.isZeroObject_iff_isZero_id X).mpr p.isZero_id_of_isEmpty)
  obtain ⟨i⟩ := ne
  have := hD i
  have nz : ¬ IsZeroObject (D i) := fun z =>
    Simple.not_isZero _ ((IsLocallyAdditive.isZeroObject_iff_isZero_id _).mp z)
  obtain ⟨e, -⟩ := (h.2 _ (p.ι₀ i) fun Z =>
    ⟨(p.inclusionFullyFaithful i Z).full, (p.inclusionFullyFaithful i Z).faithful⟩).resolve_left nz
  exact (simpleObject_iff_of_equivalence e).mp (hD i)

/-- The implication from a simple identity only needs local semisimplicity and adjoints. -/
theorem isSimple_of_simpleObject [IsLocallyAdditive B] [TwoCategory.HasAdjoints B]
    (X : B) [HasSchurDecomposition (X ⟶ X)] [SimpleObject X] : Bicategory.IsSimple X := by
  refine ⟨fun h => Simple.not_isZero _ ((IsLocallyAdditive.isZeroObject_iff_isZero_id X).mp h), ?_⟩
  intro A f hf
  obtain ⟨full, faithful⟩ := hf A
  by_cases h : IsZero f
  · exact Or.inl ((IsLocallyAdditive.isZeroObject_iff_isZero_id A).mpr
      (isZero_id_of_isZero_postcomp h))
  obtain ⟨⟨⟨_, a⟩⟩⟩ := TwoCategory.HasAdjoints.isLeftAdjoint f
  exact Or.inr ⟨equivalenceOfInclusion a h, ⟨Iso.refl f⟩⟩

end CatLib.TwoCategory

namespace CategoryTheory.Bicategory
open CatLib.TwoCategory (SimpleObject)
variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]

/-- In a presemisimple bicategory the subobject criterion agrees with
simplicity of the identity. -/
theorem Presemisimple.isSimple_iff (h : Presemisimple B) (X : B) :
    IsSimple X ↔ SimpleObject X := by
  let := h.isLocallySemisimple
  let := h.adjoints
  let := h.isLocallySemisimple.isSemisimpleCategory X X
  exact ⟨h.decomposition.simpleObject, fun _ => CatLib.TwoCategory.isSimple_of_simpleObject X⟩

end CategoryTheory.Bicategory

namespace CatLib.TwoCategory
open CategoryTheory

/-- In the presence of simple decompositions one may also test all
representably fully faithful arrows into the given object. -/
theorem FinitePresemisimple.isSimple_iff (k : Type*) [Field k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [h : FinitePresemisimple k B] (X : B) : Bicategory.IsSimple X ↔ SimpleObject X :=
  h.presemisimple.isSimple_iff X

end CatLib.TwoCategory
