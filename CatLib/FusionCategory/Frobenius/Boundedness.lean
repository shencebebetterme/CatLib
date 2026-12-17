/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:29:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Diagonal
public import CatLib.NumberTheory.BoundedPowers

/-! # Extracting integrality from the diagonal endomorphism

The estimates in §8.2 of Hexagon 2612.01644v2 concern an operator in the
exterior product. A column and a retraction suffice to read off one scalar
from each even power, without having to choose a number field containing
the column, the retraction or even the simple dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter Semisimple
open scoped TensorProduct

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] {X V : C} [Simple X]

/-- The matrix coefficient of an exterior endomorphism between the
column `i ⊠ i` and the row `q ⊠ q`, as a linear functional. -/
def blockCoefficient (i : X ⟶ V) (q : V ⟶ X) : End (exteriorSquare k V) →ₗ[k] k :=
  let row := simplePairing k X V q
  let eval := (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map row row)
  eval.comp ((LinearMap.applyₗ (i ⊗ₜ[k] i)).comp (blockAction k X X V).toLinearMap)

/-- On a split column, the coefficient of `Ω^(2*n)` is `(D / d(X))^(2*n)`. -/
theorem blockCoefficient_even_pow (p : PivotalStructure C) (i : X ⟶ V) (q : V ⟶ X)
    (hiq : i ≫ q = 𝟙 X) (D : k) (n : ℕ) :
    blockCoefficient k i q (diagonal k p V D ^ (2 * n)) =
      (D / pivotalDimension k p X) ^ (2 * n) := by
  have eq : simplePairing k X V q i = 1 := by
    rw [simplePairing_apply, hiq]
    apply (simpleScalar k X).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change 𝟙 X = (1 : k) • 𝟙 X
    rw [one_smul]
  change TensorProduct.lid k k (TensorProduct.map (simplePairing k X V q)
    (simplePairing k X V q) (blockAction k X X V _ (i ⊗ₜ[k] i))) = _
  rw [diagonal_even_pow, LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smul,
    TensorProduct.map_tmul, eq, TensorProduct.lid_tmul, one_smul, smul_eq_mul, mul_one]

end CatLib.Frobenius

namespace CatLib.Frobenius
open CategoryTheory FusionCenter

/-- Taking a subsequence preserves bounds in a fixed finite family. -/
theorem HasBoundedCoordinates.subsequence {K : Type*} [Field K] [NumberField K]
    {E : Type*} [AddCommGroup E] [Module K E] {s : ℕ → E}
    (h : HasBoundedCoordinates K s) (u : ℕ → ℕ) :
    HasBoundedCoordinates K (fun n ↦ s (u n)) := by
  obtain ⟨r, b, c, he, hb⟩ := h
  refine ⟨r, b, fun n ↦ c (u n), fun n ↦ he (u n), fun v j ↦ ?_⟩
  obtain ⟨M, hM⟩ := hb v j
  exact ⟨M, fun n ↦ hM (u n)⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (p : PivotalStructure C) {X V : C} [Simple X]

/-- Finite-place boundedness of the powers of `Ω`. A single finite family
of complex endomorphisms suffices, with coefficients in a number field
whose bounds may depend on the place and the coordinate. -/
def BoundedDiagonal (V : C) (D : ℂ) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K),
    HasBoundedCoordinates K (fun n : ℕ ↦ diagonal ℂ p V D ^ n)

/-- A bounded diagonal on `V` gives integral divisibility for every
simple retract `X` of `V`. The power estimate is on the full operator. -/
theorem isIntegral_of_bounded_diagonal (i : X ⟶ V) (q : V ⟶ X) (hiq : i ≫ q = 𝟙 X)
    (D : ℂ) (hb : BoundedDiagonal p V D) :
    IsIntegral ℤ (D / pivotalDimension ℂ p X) := by
  obtain ⟨K, hK, h⟩ := hb
  have h' := (h.subsequence (fun n ↦ 2 * n)).map ((blockCoefficient ℂ i q).restrictScalars K)
  change HasBoundedCoordinates K
    (fun n : ℕ ↦ blockCoefficient ℂ i q (diagonal ℂ p V D ^ (2 * n))) at h'
  simp_rw [blockCoefficient_even_pow ℂ p i q hiq D, pow_mul] at h'
  exact IsIntegral.of_pow (by decide : 0 < 2) h'.isIntegral_of_pow

/-- It suffices to produce an endomorphism satisfying the product trace
identity and having bounded powers, without identifying its dual bases. -/
theorem isIntegral_of_trace_test (i : X ⟶ V) (q : V ⟶ X) (hiq : i ≫ q = 𝟙 X)
    (D : ℂ) (T : End (exteriorSquare ℂ V))
    (ht : ∀ a b : V ⟶ V, traceTest ℂ p T.asHom a b =
      D * comparisonTrace ℂ p.iso V (a ≫ b))
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hb : HasBoundedCoordinates K (fun n : ℕ ↦ T ^ n)) :
    IsIntegral ℤ (D / pivotalDimension ℂ p X) := by
  have eq : T = diagonal ℂ p V D := End.ext ((traceTest_iff ℂ p D _).mp ht)
  rw [eq] at hb
  exact isIntegral_of_bounded_diagonal p i q hiq D ⟨K, inferInstance, hb⟩

end CatLib.Frobenius
