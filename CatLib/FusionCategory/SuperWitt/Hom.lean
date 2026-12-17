/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:26:09 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.BaseChangeCenter
public import CatLib.FusionCategory.SuperWitt.BaseChangeProduct

/-! # The homomorphism from the ordinary to the super-Witt group

The map `W → sW` sends `[C]` to `[C ⊠ sVec]`. The construction uses
the explicit comparison of scalar extensions with relative centers and
the product decomposition by centralizers.

See Davydov–Nikshych–Ostrik, *On the structure of the Witt group of
braided fusion categories*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- Scalar extension respects braided equivalence, Deligne products and
all Drinfeld center relations. -/
theorem baseChange_invariant : Witt.IsInvariant (fun X : Witt.Model k => classOf X.tensorSVec) where
  equiv X Y e := of_equivalence (baseChangeCongr (X := X) (Y := Y) e)
  add _ _ _ p := baseChange_add p
  zero A _ _ := baseChange_center k A

/-- The standard group homomorphism `W(k) → sW(k)` given by tensoring
with super vector spaces. -/
def baseChange : WittGroup k →+ SuperWittGroup k :=
  Witt.descend _ (baseChange_invariant k)

variable {k}

@[simp] theorem baseChange_classOf (X : Witt.Model k) :
    baseChange k (Witt.classOf X) = classOf X.tensorSVec :=
  Witt.descend_classOf _ _ X

/-- The value at a class is independent of the realization of its scalar extension. -/
theorem baseChange_eq_of_centralizer {X : Witt.Model k} {Z : Model k}
    (j : LinearBraidedEmbedding k X.C Z.C)
    (test : ∀ W, Z.base.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W) :
    baseChange k (Witt.classOf X) = classOf Z :=
  (baseChange_classOf X).trans (of_equivalence (baseChangeEquivalence (X := X) (Z := Z) j test))

end CatLib.SuperWitt
