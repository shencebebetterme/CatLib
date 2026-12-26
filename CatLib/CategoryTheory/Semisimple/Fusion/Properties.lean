/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Semisimple.Fusion.
-/
module
public import CatLib.CategoryTheory.Semisimple.Fusion
public import CatLib.CategoryTheory.Semisimple.SimpleFamilies.Properties

@[expose] public section
/-! # Multiplicities in tensor products of a linear monoidal category with duals -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Fusion

variable [HasKernels C]
variable {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)]

/-- **Non-vanishing of dimensions.** Let `X` be simple with the unit simple, `(X, X')` an exact
pairing and `X ⊗ X'` a finite biproduct of simple objects. Then the composite of the
coevaluation `𝟙 ⟶ X ⊗ X'` with any nonzero morphism `X ⊗ X' ⟶ 𝟙` is nonzero. -/
theorem coevaluation_comp_ne_zero (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (X X' : C) [Simple X] [Simple (𝟙_ C)] [ExactPairing X X']
    (e : X ⊗ X' ≅ ⨁ S) {ε' : X ⊗ X' ⟶ 𝟙_ C} (hε' : ε' ≠ 0) : η_ X X' ≫ ε' ≠ 0 :=
  comp_ne_zero_of_finrank_eq_one (k := k) e (𝟙_ C) (finrank_unit_hom_tensor_of_simple X X')
    (coevaluation_ne_zero X X' (id_nonzero X)) hε'

end Fusion

end CategoryTheory.Semisimple
