/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.Nerve.NondegenerateSpace
public import CatLib.TwoCategory.WittClassContexts

@[expose] public section
/-!
# Uniqueness of the Witt class map

## Main results

* `CatLib.HigherCategory.MultifusionClassification.homotopic_of_isWittClass`: between given models of
  the superspaces `BMF1C^ndeg(sVect)` and `Witt(sVect)`, the map `[-]` is unique up to homotopy.
-/

universe u

open CategoryTheory HigherCat CatLib.TwoCategory CatLib.HigherCategory.MultifusionClassification.WittVertices

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k]

/-- The map `[-]` sends strings of equivalences to the strings of their one-object deloopings. -/
theorem homotopic_of_isWittClass_delooping {B W : Superspace.{u + 1}} [SSet.KanComplex W.X]
    {v : nondegenerateSpace k ⟶ B} {w : witt k ⟶ W} {Br : B ⟶ W} (h : IsWittClass v w Br) :
    Superspace.Homotopic (CatLib.TwoCategory.ofStrings k ≫ v ≫ Br)
      (contextClass (positiveDelooping k) positiveDelooping_map_parity ≫ w) :=
  ((isWittClass_iff positiveDelooping_map_parity (positiveUnit k)).1 h).2.2

/-- Two equivariant maps that are the Witt class map `[-]` between the same models of
`BMF1C^ndeg(sVect)` and `Witt(sVect)` are homotopic: they agree up to homotopy on strings of
compatible equivalences, which already carry the homotopy type of `BMF1C^ndeg(sVect)`. -/
theorem homotopic_of_isWittClass {B W : Superspace.{u + 1}} [SSet.KanComplex W.X]
    {v : nondegenerateSpace k ⟶ B} {w : witt k ⟶ W} {Br Br' : B ⟶ W} (h : IsWittClass v w Br)
    (h' : IsWittClass v w Br') : Superspace.Homotopic Br Br' := by
  refine homotopic_of_precomp (CatLib.TwoCategory.ofStrings k ≫ v) ?_ ?_
  · exact (isWeakEquivalence_ofStrings_nondegenerateSpace k).comp h.isWeakEquivalence_left
  · have e := (homotopic_of_isWittClass_delooping h).trans
      (homotopic_of_isWittClass_delooping h').symm
    simpa [Superspace.Homotopic] using e

end CatLib.HigherCategory.MultifusionClassification
