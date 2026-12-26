/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.Semisimple.Fusion.
-/
module
public import Canon.Lemmas.Semisimple.Fusion
public import Canon.Lemmas.Semisimple.Multiplicity.Additional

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

/-- In an exact pairing `(Y, Y')` with `Y'` simple and `Y` a finite biproduct of simple objects,
`Y` is simple. -/
theorem simple_of_exactPairing_right (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (Y Y' : C) [Simple Y'] [ExactPairing Y Y'] (e : Y ≅ ⨁ S) :
    Simple Y :=
  simple_of_finrank_end_eq_one (k := k) e
    ((finrank_end_eq_of_exactPairing Y Y').symm.trans (finrank_endomorphism_simple_eq_one k Y'))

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
