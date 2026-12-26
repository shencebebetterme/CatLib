/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.DeloopingAdjunction
public import CatLib.TwoCategory.Classification.Kan.StrictModels
public import CatLib.TwoCategory.Classification.WittClass.Laws

@[expose] public section
/-!
# Strict models of the map to the Witt space

The map `[-]` between models of `BMF1C^ndeg(sVect)` and `Witt(sVect)` agrees with the map of
contexts up to homotopy.  There are models for which it agrees strictly, and they give the same
spaces of maps with a lift.

## Main result

* `CatLib.HigherCategory.MultifusionClassification.exists_strict_models`
-/

universe u

open CategoryTheory HigherCat CatLib.TwoCategory CatLib.HigherCategory.MultifusionClassification.WittVertices

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k]

variable (k) in
/-- The delooping as a map of superspaces. -/
noncomputable def deloopingMap :
    (SVectNondegenerate.parityAction (k := k)).superspace ⟶ wittVertices k :=
  IdInvolution.superspaceMap (positiveDelooping k) positiveDelooping_map_parity

variable (k) in
/-- The delooping is a weak equivalence, as it is left adjoint to taking endomorphisms of the
unit. -/
theorem isEquivariantWeakEquivalence_deloopingMap :
    IsEquivariantWeakEquivalence (deloopingMap k) :=
  isWeakEquivalence_nerveMap_of_adjunction (deloopingAdjunction k)

/-- **The map to the Witt space may be taken strict on contexts.** -/
theorem exists_strict_models {B W : Superspace.{u + 1}} [SSet.KanComplex B.X] [SSet.KanComplex W.X]
    (v : nondegenerateSpace k ⟶ B) (w : witt k ⟶ W) (Br : B ⟶ W)
    (hv : IsEquivariantWeakEquivalence v) (hw : IsEquivariantWeakEquivalence w)
    (h : IsWittClass v w Br) :
    ∃ (B' W' : Superspace.{u + 1}) (_ : SSet.KanComplex B'.X) (_ : SSet.KanComplex W'.X)
      (v' : wittVertices k ⟶ B') (w' : witt k ⟶ W') (Br' : B' ⟶ W'),
      IsEquivariantWeakEquivalence v' ∧ IsEquivariantWeakEquivalence w' ∧
      v' ≫ Br' = wittClass k ≫ w' ∧
      ∀ {X X' : Superspace.{u + 1}} (f : X ⟶ X'), AreEquivalent
        (hoPullback (Superspace.mapSpacePost X Br) (Superspace.mapSpacePre f W))
        (hoPullback (Superspace.mapSpacePost X Br') (Superspace.mapSpacePre f W')) := by
  exact exists_strict_models_of (i := CatLib.TwoCategory.ofStrings k) (d := deloopingMap k)
    (isWeakEquivalence_ofStrings_nondegenerateSpace k) (isEquivariantWeakEquivalence_deloopingMap k)
      hv hw (homotopic_of_isWittClass_delooping h)

end CatLib.HigherCategory.MultifusionClassification
