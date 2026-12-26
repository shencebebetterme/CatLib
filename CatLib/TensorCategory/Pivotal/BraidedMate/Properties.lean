/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Pivotal.BraidedMate.
-/
module
/-
Mates of braidings: with respect to the tensor pairings, the mate of the braiding of two
objects is the braiding of their duals.
-/
public import CatLib.TensorCategory.Center.Averaging.Mate.Properties
public import CatLib.TensorCategory.Pivotal.BraidedMate
public import CatLib.TensorCategory.Pivotal.Twist.Properties

@[expose] public section
/-! # Mates of braidings -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [BraidedCategory C]

/-- The mate of the double braiding of `X` and `Y`, with respect to the tensor pairing, is the
double braiding of the duals `Y'` and `X'`. -/
theorem rightMate_monodromy (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    rightMate (X ⊗ Y) (Y' ⊗ X') (X ⊗ Y) (Y' ⊗ X') (CatLib.doubleBraiding X Y).hom = (CatLib.doubleBraiding Y' X').hom := by
  dsimp only [CatLib.doubleBraiding, Iso.trans_hom]
  rw [CenterInduction.rightMate_comp (Y' := X' ⊗ Y'),
    rightMate_braiding X X' Y Y', rightMate_braiding Y Y' X X']

end Pivotal
