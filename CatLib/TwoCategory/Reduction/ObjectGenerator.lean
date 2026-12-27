/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A finite semisimple 2-category has an object of which all objects are retracts.
-/
public import CatLib.CategoryTheory.Bicategory.PointFamily.Basic
public import CatLib.CategoryTheory.Bicategory.HomModule.Condensed

@[expose] public section
/-!
# An object generating a finite semisimple 2-category

The direct sum `R` of representatives of the simple objects of a finite semisimple 2-category
covers every object: the identity of every `c` is a retract of a composite `c ⟶ R ⟶ c`.

* `CatLib.TwoCategory.Reduction.exists_objectGenerator`: the object.
-/

universe w v u w₀

open CategoryTheory Bicategory Limits

noncomputable section

namespace CatLib.TwoCategory.Reduction

variable {B : Type u} [Bicategory.{w, v} B]

variable {k : Type w₀} [Field k] [IsAlgClosed k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]

include k in
/-- **A finite semisimple 2-category has an object of which all objects are retracts.** -/
theorem exists_objectGenerator (hB : IsFiniteSemisimpleTwoCategory B k) :
    ∃ R : B, Nonempty (∀ c, PointRetraction R c) := by
  obtain ⟨R, hR⟩ := hB.exists_forall_retract
  refine ⟨R, ⟨fun c => ?_⟩⟩
  exact (show Nonempty (PointRetraction R c) from (hR c).elim fun f ⟨g, s, r, h⟩ =>
    ⟨⟨f, g, s, r, h⟩⟩).some

end CatLib.TwoCategory.Reduction

end
