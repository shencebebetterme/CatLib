/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:53:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.StructuralMap
public import CatLib.CategoryTheory.Monoidal.FormalInclusion
public import CatLib.CategoryTheory.Monoidal.Braid.BraidedEvaluation

/-! # Joyal–Street coherence for braided tensor categories

Two structural paths between the same words agree universally if and only
if their Artin braids agree. The words may have several sorts, repeated
variables and arbitrarily many units. The proof passes through a formal
coproduct of all the inputs to deduce the labelled case from tensor powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Limits FormalCoproduct Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w
variable {I : Type w} {a b : Boundary I} {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem Boundary.subfamily_map {c d : I → FormalCoproduct.{w} C} (f : c ⟶ d)
    (h : ∀ i, Subfamily (f i)) (a : Boundary I) : Subfamily (a.map f) := by
  induction a with
  | empty => exact .id _
  | wire i => exact h i
  | pair a b ih jh => exact ih.tensor jh

namespace StructuralPath

/-- Replace every variable by one strand and read the resulting braid in
the Artin presentation at the source width. -/
def braid (p : StructuralPath I a b) :=
  Braid.artin (p.iso (fun _ => Braid.strand)).hom

theorem braid_iff (p q : StructuralPath I a b) :
    p.braid = q.braid ↔
      (p.iso (fun _ => Braid.strand)).hom = (q.iso (fun _ => Braid.strand)).hom :=
  ⟨Braid.hom_ext, congrArg Braid.artin⟩

variable [BraidedCategory C]

/-- An Artin braid equality is valid at every single object of every
braided monoidal category, via the universal functor. -/
theorem uniform (X : C) (p q : StructuralPath I a b) (h : p.braid = q.braid) :
    (p.iso (fun _ => X)).hom = (q.iso (fun _ => X)).hom := by
  let e : (fun _ : I => X) ≅ (Braid.evaluate X).obj ∘ (fun _ => Braid.strand) :=
    { hom := fun _ => (Braid.evaluateStrand X).inv
      inv := fun _ => (Braid.evaluateStrand X).hom
      hom_inv_id := funext fun _ => Iso.inv_hom_id _
      inv_hom_id := funext fun _ => Iso.hom_inv_id _ }
  have : IsIso (b.map e.hom) := ((b.functor C).mapIso e).isIso_hom
  apply (cancel_mono (b.map e.hom)).mp
  rw [← iso_naturality, ← iso_naturality, map_eq _ (Braid.evaluate X) p q ((p.braid_iff q).mp h)]

/-- Equal braids imply equal maps for every assignment of objects.
No coproduct, finiteness or additivity hypotheses are required. -/
theorem braided_coherence (c : I → C) (p q : StructuralPath I a b) (h : p.braid = q.braid) :
    (p.iso c).hom = (q.iso c).hom := by
  let S : FormalCoproduct.{w} C := ⟨I, c⟩
  let f : ((incl.{w} C).obj ∘ c) ⟶ (fun _ : I => S) :=
    fun i => Hom.fromIncl (Y := S) i (𝟙 (c i))
  have m := (b.subfamily_map f (fun i => subfamily_of_entry S i)).mono
  apply reflect_eq c (incl.{w} C)
  apply (cancel_mono (b.map f)).mp
  rw [← iso_naturality, ← iso_naturality, uniform S p q h]

theorem naturalIso_eq_of_braid (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (p q : StructuralPath I a b) (h : p.braid = q.braid) :
    p.naturalIso C = q.naturalIso C :=
  Iso.ext (NatTrans.ext (funext fun c => braided_coherence c p q h))

/-- Necessity already follows by testing in the small braid category.
The sufficiency result above works with arbitrary object and hom universes. -/
theorem braided_coherence_iff (p q : StructuralPath I a b) :
    (∀ (D : Type) [SmallCategory D] [MonoidalCategory D] [BraidedCategory D]
      (d : I → D), (p.iso d).hom = (q.iso d).hom) ↔ p.braid = q.braid :=
  ⟨fun h => (p.braid_iff q).mpr (h Braid (fun _ => Braid.strand)),
    fun h _ _ _ _ d => braided_coherence d p q h⟩

theorem braided_naturalIso_iff (p q : StructuralPath I a b) :
    (∀ (D : Type) [SmallCategory D] [MonoidalCategory D] [BraidedCategory D],
      p.naturalIso D = q.naturalIso D) ↔ p.braid = q.braid :=
  ⟨fun h => (p.braid_iff q).mpr (NatTrans.congr_app (congrArg Iso.hom (h Braid))
    (fun _ => Braid.strand)), fun h D _ _ _ => naturalIso_eq_of_braid D p q h⟩

end StructuralPath
end CatLib.StringDiagram
