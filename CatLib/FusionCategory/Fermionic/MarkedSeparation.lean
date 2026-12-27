/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:36:33 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.MarkedCount
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Separation of minimal extensions by their targets

Distinct marked classes over the same slightly degenerate base remain
distinct after forgetting the marking and even after adjoining arbitrary
Drinfeld centers on the two sides.
-/

public section
namespace CatLib.Fermionic.Extension
open TensorCategory

/-- The targets of different marked minimal extensions are neither braided
equivalent nor stably equivalent. In particular this separates the targets
of all sixteen classes over super vector spaces. -/
theorem not_equivalent_of_cls_ne {B : SuperWitt.Model ℂ} {M N : Extension B}
    (h : M.cls ≠ N.cls) :
    ¬ IsBraidedEquivalent ℂ M.carrier N.carrier ∧ ¬ Witt.StablyEquivalent M.X N.X := by
  have ne : Witt.classOf M.X ≠ Witt.classOf N.X :=
    fun e => h (witt_injective (B := B) e)
  refine ⟨fun e => ?_, fun e => ne ((Witt.class_eq_iff_stablyEquivalent M.X N.X).mpr e)⟩
  obtain ⟨f⟩ := (isBraidedEquivalent_iff_nonempty ℂ _ _).mp e
  exact ne (Witt.of_equivalence f)

end CatLib.Fermionic.Extension
