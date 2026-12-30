/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:19:44 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingSymbols
public import CatLib.FusionCategory.FusionMultiplicity.SlotBasis

/-! # Braiding matrices on trivalent vertices

The row index specifies the vertex before braiding. The column index
specifies the vertex in the reversed tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}

/-- Entry by entry comparison with the categorical braiding on the homogeneous lines. -/
def Recoupling.HasBraidingMatrices (A : N.Recoupling k)
    (b : BraidedCategory A.Space)
    (R : ∀ a b c, Matrix (N.Slot a b c) (N.Slot b a c) k) : Prop :=
  ∀ a b c (i : N.Slot a b c),
    A.slotVertex a b c i ≫ (β_ (A.simpleLine a) (A.simpleLine b)).hom =
      ∑ j : N.Slot b a c, R a b c i j • A.slotVertex b a c j

end CatLib.FusionMultiplicity.Rules
