/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:29:03 +08:00
-/
module

public import CatLib.QuantumTopology.Semisimple
public import CatLib.TwoCategory.ObjectEquivalence
public import CatLib.TwoCategory.Prefusion
public import CatLib.TwoCategory.SimpleInclusion
public import CatLib.TwoCategory.SummandInclusion
public import CatLib.CategoryTheory.Bicategory.Presemisimple.SimpleIdentity

/-! # From decompositions to Douglas–Reutter presemisimplicity

CatLib tests a simple object by its identity arrow. The subobject
definition tests all representably fully faithful arrows into the object.
A nonzero inclusion of a simple summand suffices for the reverse direction.
Neither the comparison nor the biproduct calculation needs strictness.
-/

public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]

omit [∀ X Y : B, Abelian (X ⟶ Y)] in
theorem HasAdjoints.both [TwoCategory.HasAdjoints B] {X Y : B} (f : X ⟶ Y) :
    Bicategory.HasAdjoints f := by
  obtain ⟨⟨⟨_, a⟩⟩⟩ := TwoCategory.HasAdjoints.isLeftAdjoint f
  obtain ⟨⟨⟨_, b⟩⟩⟩ := TwoCategory.HasAdjoints.isRightAdjoint f
  exact ⟨⟨_, ⟨a⟩⟩, _, ⟨b⟩⟩

theorem DirectSum.isDirectSum [LocallyAdditive B] {n : ℕ} {D : Fin n → B} {X : B}
    (p : DirectSum D X) : Bicategory.IsDirectSum D X := by
  refine ⟨p.ι₀, p.π, fun i => ⟨p.diagonal i⟩, p.offDiagonal,
    biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨?_⟩⟩
  let F := fun i => ((𝟙 X ≫ p.π i) ≫ p.ι₀ i)
  let e : ⨁ F ≅ 𝟙 X := (biproduct.isLimit F).conePointUniqueUpToIso
    (p.resolutionBilimit (𝟙 X)).isLimit
  exact biproduct.mapIso (g := F)
    (fun i => whiskerRightIso (λ_ (p.π i)).symm (p.ι₀ i)) ≪≫ e

/-- A subobject-simple object has a nonzero summand, which must be an equivalence. -/
theorem HasSimpleDecompositions.simpleObject [LocallyAdditive B]
    (d : HasSimpleDecompositions B) {X : B} (h : Bicategory.IsSimple X) : SimpleObject X := by
  let := LocallyAdditive.toIsLocallyAdditive (B := B)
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

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The implication from a simple identity only needs local semisimplicity and adjoints. -/
theorem isSimple_of_simpleObject [LocallyFiniteSemisimple k B] [TwoCategory.HasAdjoints B]
    (X : B) [SimpleObject X] : Bicategory.IsSimple X := by
  let := LocallyAdditive.toIsLocallyAdditive (B := B)
  refine ⟨fun h => Simple.not_isZero _ ((IsLocallyAdditive.isZeroObject_iff_isZero_id X).mp h), ?_⟩
  intro A f hf
  obtain ⟨full, faithful⟩ := hf A
  by_cases h : IsZero f
  · exact Or.inl ((IsLocallyAdditive.isZeroObject_iff_isZero_id A).mpr
      (isZero_id_of_isZero_postcomp h))
  obtain ⟨⟨⟨_, a⟩⟩⟩ := TwoCategory.HasAdjoints.isLeftAdjoint f
  exact Or.inr ⟨equivalenceOfInclusion k a h, ⟨Iso.refl f⟩⟩

namespace FinitePresemisimple
variable [FinitePresemisimple k B]

include k in
theorem isSimple_iff (X : B) : Bicategory.IsSimple X ↔ SimpleObject X :=
  ⟨(decomposition (k := k)).simpleObject, fun _ => isSimple_of_simpleObject k X⟩

/-- All presemisimplicity data come from the given CatLib structure. -/
theorem presemisimple :
    letI := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
    Bicategory.Presemisimple k B := by
  let := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
  have h : Bicategory.LocallySemisimple k B :=
    fun X Y => (LocallyFiniteSemisimple.homSemisimple k X Y).toIsSemisimpleCategory
  have := h.locallyPointed
  refine ⟨h, fun f => TwoCategory.HasAdjoints.both f, ?_, ?_⟩
  · intro X
    obtain ⟨n, D, hD, ⟨p⟩⟩ := decomposition (k := k) X
    exact ⟨n, D, X, fun i => ((isSimple_iff k _).mpr (hD i)).isSimpleObject, p.isDirectSum,
      𝟙 X, 𝟙 X, ⟨(ρ_ _).symm⟩, ⟨ρ_ _⟩⟩
  · intro X hX
    exact ⟨h X X, fun f => TwoCategory.HasAdjoints.both f, (isSimple_iff k X).mp hX.isSimple⟩

end FinitePresemisimple
end CatLib.TwoCategory
