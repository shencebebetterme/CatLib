/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Realisations of fusion rules in a linear monoidal category with a dagger: orthonormal
decompositions, squared norms of the basis vectors, and the orthonormal rescaling.
-/
public import CatLib.FusionCategory.FSymbol.Braided
public import CatLib.FusionCategory.FSymbol.Multiplicity
public import CatLib.FusionCategory.Unitarity.Linear
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
open CatLib
/-! # Realisations and daggers -/

namespace FSymbol

open CategoryTheory MonoidalCategory CatLib.TensorCategory CatLib.DaggerCategory

universe v u v' u' uS

section RescaleBraided

variable {k : Type*} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N)

/-- Rescaling the basis vectors multiplies the R-symbol of a channel of `s ⊗ t` by the ratio of
the scalars of the channels of `s ⊗ t` and of `t ⊗ s`. -/
theorem Realization.rescale_rSymbol (g : S → S → S → kˣ) (s t u : S) :
    (R.rescale g).rSymbol s t u = (g s t u * (g t s u)⁻¹ : kˣ) * R.rSymbol s t u := by
  simp only [Realization.rSymbol, Realization.rescale, Linear.smul_comp, Linear.comp_smul,
    R.coeff_smul, Units.val_mul]
  ring

end RescaleBraided

end FSymbol
