/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:09:52 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.TorsionWitness
public import CatLib.CategoryTheory.Homological.Bar.HochschildExt

/-! # Hochschild cohomology and ordinary Ext can differ in degree two

For `A = ℤ[x]/(2x,x²)` and coefficients in the augmentation bimodule
`ℤ`, all positive relative groups vanish. The nonzero ordinary class
comes from the syzygy map to `ℤ/2` and the reduction short exact
sequence. This tests the last comparison of GHS Example 2.11.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping.SquareZero
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
open TrivSqZeroExt

local notation "a₀" => ScalarExtension.adjunction ℤ R

/-- The degree-two class obtained by composition in derived-category Ext. -/
def witness : Abelian.Ext.{0} source integers 2 :=
  presentation.exact.extClass.comp
    ((Abelian.Ext.mk₀ detect).comp quotient_exact.extClass rfl) rfl

theorem witness_ne_zero : witness ≠ 0 := by
  let := free_projective
  let := torsion_free
  exact Bar.torsion_ext_two presentation.exact quotient_exact syzygy_killed detect detect_ne_zero

theorem bar_vanishing (n : ℕ) :
    Subsingleton ((bar ℤ A integers).homology (n+1)) := by
  let := torsion_free
  let := free_projective
  have p : IsProjectiveRelativeTo forget free :=
    (IsProjectiveRelativeTo.iff_split_counit (a₀)).mpr (Bar.split_of_projective (a₀) free)
  -- Use the ground-ring linear structure of the arbitrary-base comparison.
  let : Linear ℤ (ModuleCat.{0} R) := ModuleCat.Algebra.instLinear
  exact Bar.torsion_syzygy (N := integers) ℤ (a₀) presentation p syzygy_killed n

theorem hochschild_vanishing (n : ℕ) :
    Subsingleton ((hochschild ℤ A integers).homology (n+1)) := by
  let := bar_vanishing n
  exact (relativeEquiv ℤ A integers (n+1)).injective.subsingleton

/-- There is no bijection, even forgetting all linear structure. -/
theorem counterexample :
    IsEmpty (((hochschild ℤ A integers).homology 2) ≃ Abelian.Ext.{0} source integers 2) := by
  constructor
  intro e
  let := hochschild_vanishing 1
  let := e.surjective.subsingleton
  exact witness_ne_zero (Subsingleton.elim _ _)

end CatLib.Enveloping.SquareZero
