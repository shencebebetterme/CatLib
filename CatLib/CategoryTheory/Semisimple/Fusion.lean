/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.SimpleFamilies
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section
/-! # Multiplicities in tensor products of a linear monoidal category with duals -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The bijection `(X ⊗ Y ⟶ Z) ≃ (X ⟶ Z ⊗ Y')` of an exact pairing `(Y, Y')`, as a linear
equivalence. -/
noncomputable def tensorRightHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  { tensorRightHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorRightHomEquiv]
    map_smul' := fun r f => by simp [tensorRightHomEquiv] }

/-- The bijection `(Y' ⊗ X ⟶ Z) ≃ (X ⟶ Y ⊗ Z)` of an exact pairing `(Y, Y')`, as a linear
equivalence. -/
noncomputable def tensorLeftHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  { tensorLeftHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorLeftHomEquiv]
    map_smul' := fun r f => by simp [tensorLeftHomEquiv] }

/-- For an exact pairing `(Y, Y')`, morphisms `𝟙 ⟶ Y ⊗ Y'` correspond to endomorphisms of
`Y`. -/
theorem finrank_unit_hom_tensor (Y Y' : C) [ExactPairing Y Y'] :
    finrank k (𝟙_ C ⟶ Y ⊗ Y') = finrank k (Y ⟶ Y) := by
  rw [← (tensorRightHomLinearEquiv (k := k) (𝟙_ C) Y Y' Y).finrank_eq]
  exact (Linear.homCongr k (λ_ Y) (Iso.refl Y)).finrank_eq

/-- For an exact pairing `(Y, Y')`, morphisms `Y' ⊗ Y ⟶ 𝟙` correspond to endomorphisms of
`Y`. -/
theorem finrank_tensor_hom_unit (Y Y' : C) [ExactPairing Y Y'] :
    finrank k (Y' ⊗ Y ⟶ 𝟙_ C) = finrank k (Y ⟶ Y) := by
  rw [(tensorLeftHomLinearEquiv (k := k) Y Y Y' (𝟙_ C)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl Y) (ρ_ Y)).finrank_eq

/-- The two objects of an exact pairing have endomorphism spaces of the same dimension. -/
theorem finrank_end_eq_of_exactPairing (Y Y' : C) [ExactPairing Y Y'] :
    finrank k (Y' ⟶ Y') = finrank k (Y ⟶ Y) := by
  rw [← finrank_tensor_hom_unit (k := k) Y Y',
    (tensorRightHomLinearEquiv (k := k) Y' Y Y' (𝟙_ C)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl Y') (λ_ Y')).finrank_eq.symm

omit [Linear k C] [MonoidalLinear k C] in
/-- The coevaluation of an exact pairing on a nonzero object is nonzero. -/
theorem coevaluation_ne_zero (Y Y' : C) [ExactPairing Y Y'] (hY : 𝟙 Y ≠ 0) : η_ Y Y' ≠ 0 := by
  intro h
  have := ExactPairing.evaluation_coevaluation Y Y'
  rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at this
  apply hY
  have h2 : (λ_ Y).inv ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (ρ_ Y).hom = 𝟙 Y := by simp
  rw [← h2, ← this]; simp

omit [Linear k C] [MonoidalLinear k C] in
/-- The evaluation of an exact pairing on a nonzero object is nonzero. -/
theorem evaluation_ne_zero (Y Y' : C) [ExactPairing Y Y'] (hY : 𝟙 Y ≠ 0) : ε_ Y Y' ≠ 0 := by
  intro h
  have := ExactPairing.evaluation_coevaluation Y Y'
  rw [h, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at this
  apply hY
  have h2 : (λ_ Y).inv ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (ρ_ Y).hom = 𝟙 Y := by simp
  rw [← h2, ← this]; simp

section Fusion

variable [HasKernels C]
variable {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)]

section

variable [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- A simple object `Y` and an object `Y'` in exact pairing with it: the unit occurs exactly
once in `Y ⊗ Y'`, counted by morphisms from the unit. -/
theorem finrank_unit_hom_tensor_of_simple (Y Y' : C) [Simple Y] [ExactPairing Y Y'] :
    finrank k (𝟙_ C ⟶ Y ⊗ Y') = 1 := by
  rw [finrank_unit_hom_tensor, finrank_endomorphism_simple_eq_one k Y]

/-- **Frobenius reciprocity for multiplicities.** For an exact pairing `(Y', Y)`, a simple
object `X` and `Z ⊗ Y'` a finite biproduct of simple objects, the multiplicity of `Z` in
`X ⊗ Y` (morphisms `Z ⟶ X ⊗ Y`) equals the multiplicity of `X` in `Z ⊗ Y'`. -/
theorem finrank_hom_tensor_eq_finrank_hom_tensor_dual (X Y Y' Z : C) [Simple X]
    [ExactPairing Y' Y] (e : Z ⊗ Y' ≅ ⨁ S) :
    finrank k (Z ⟶ X ⊗ Y) = finrank k (X ⟶ Z ⊗ Y') := by
  rw [← (tensorRightHomLinearEquiv (k := k) Z Y' Y X).finrank_eq,
    finrank_hom_comm_of_iso_biproduct e X]

end

/-- In an exact pairing `(Y, Y')` with `Y` simple and `Y'` a finite biproduct of simple objects,
`Y'` is simple. -/
theorem simple_of_exactPairing_left (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (Y Y' : C) [Simple Y] [ExactPairing Y Y'] (e : Y' ≅ ⨁ S) :
    Simple Y' :=
  simple_of_finrank_end_eq_one (k := k) e
    ((finrank_end_eq_of_exactPairing Y Y').trans (finrank_endomorphism_simple_eq_one k Y))

end Fusion

end CategoryTheory.Semisimple
