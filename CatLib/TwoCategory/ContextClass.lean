/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.PositiveDelooping
public import CatLib.TwoCategory.SuperspaceHomotopy

@[expose] public section
/-! # Maps to the Witt space given by functorial contexts -/

universe u

open CategoryTheory CatLib.HigherCategory.MultifusionClassification.WittVertices

namespace CatLib.TwoCategory

variable {k : Type u} [Field k] (F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0)
  (hF : ∀ A, F.map (SVectNondegenerate.parityAction.app A) =
    (WittContext.parityAction 0).app (F.obj A))

/-- The map to `Witt(sVect)` from strings of compatible braided equivalences that is given by
contexts `F A` on one object, functorial in `A` and compatible with the parity. -/
noncomputable def contextClass : (SVectNondegenerate.parityAction (k := k)).superspace ⟶ witt k :=
  IdInvolution.superspaceMap F hF ≫ wittClass k

variable {F}

end CatLib.TwoCategory
