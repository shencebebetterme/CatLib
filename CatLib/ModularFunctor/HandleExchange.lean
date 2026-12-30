/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:32:12 +08:00
-/
module

public import CatLib.ModularFunctor.HandleEncircling

/-! # Exchanging the two cuts of the closed torus

The longitude fuses a simple into the core of a solid torus. The meridian
encircles the core by the corresponding ribbon loop. Already an injective
linear map exchanging these operations on the vacuum forces modularity.
Conversely, modularity supplies a normalized exchange on the whole block.

We use the orientation in which the matrix of the exchange is the ordinary
Hopf trace divided by a square root of the global dimension. This convention
pairs with the inverse of the meridian twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "V" => 𝟙_ C ⟶ handleObject (C := C) k
local notation "e" => vacuumTorusCoordinates (C := C) k
local notation "u" => fusionUnitClass (C := C) k

/-- Fuse the probe with the core, in the basis of simple cups. -/
def handleLongitude (a : L) : (V) →ₗ[k] (V) :=
  (e).symm.toLinearMap ∘ₗ Matrix.toLin' (labelMatrix k a) ∘ₗ (e).toLinearMap

theorem vacuumTorusCoordinates_longitude (x : V) (a : L) :
    e (handleLongitude k a x) = labelMatrix k a *ᵥ e x := by
  exact (e).apply_symm_apply _

theorem handleLongitude_vacuum (a : L) :
    handleLongitude k a (handleVacuum k) = handleBasis k a := by
  apply (e).injective
  rw [vacuumTorusCoordinates_longitude, ← handleBasis_vacuum, vacuumTorusCoordinates_basis,
    vacuumTorusCoordinates_basis, Matrix.mulVec_single_one]
  funext i
  have h := congrArg (fun z : ℤ => (z : k)) (simpleFusionMatrix_unitColumn k a i)
  simpa [labelMatrix, simpleFusionMatrix, Int.cast_natCast, apply_ite Int.cast,
    Pi.single_apply, Matrix.col] using h

variable [BraidedCategory C] (r : RibbonStructure C)
local notation "d" => ribbonSimpleDimensionOver k r
local notation "S" => r.sMatrix k
local notation "D" => ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2

/-- A change of cut intertwining longitude and meridian only on the
vacuum has a constrained matrix. Every row is fixed by the image of
the vacuum in that row. No nondegeneracy is assumed here. -/
theorem handleExchange_matrix (A : (V) →ₗ[k] (V))
    (h : ∀ a : L, A (handleBasis k a) = A (handleVacuum k) ≫ handleEncircling k r a) :
    LinearMap.toMatrix' ((e).toLinearMap ∘ₗ A ∘ₗ (e).symm.toLinearMap) =
      diagonal (fun i => e (A (handleVacuum k)) i / d i) * S := by
  ext i a
  rw [LinearMap.toMatrix'_apply, diagonal_mul, ← vacuumTorusCoordinates_basis k a]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    h, vacuumTorusCoordinates_encircling, Matrix.toLin'_apply, hopfDiagonal,
    Matrix.mulVec_diagonal]
  ring

/-- Injectivity suffices for the converse. Neither the matrix of the
move nor any condition on the image of the vacuum is prescribed. -/
theorem isModular_of_handleExchange (A : (V) →ₗ[k] (V)) (inj : Function.Injective A)
    (h : ∀ a : L, A (handleBasis k a) = A (handleVacuum k) ≫ handleEncircling k r a) :
    r.IsModular k := by
  have hA : IsUnit (LinearMap.toMatrix' ((e).toLinearMap ∘ₗ A ∘ₗ (e).symm.toLinearMap)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hxy
    exact (e).symm.injective (inj ((e).injective hxy))
  rw [handleExchange_matrix k r A h, Matrix.isUnit_iff_isUnit_det, det_mul] at hA
  exact (r.isModular_iff_det_ne_zero k).mpr (right_ne_zero_of_mul hA.ne_zero)


/-- The normalized S-move on the actual one-handle block. -/
def handleExchange (hm : r.IsModular k) {δ : k} (hδ : δ ^ 2 = D) : (V) ≃ₗ[k] (V) :=
  let nz : δ ≠ 0 := fun hz => ribbonGlobalDimension_ne_zero_over k r hm
    (by simpa [hz] using hδ.symm)
  let hu : IsUnit (δ⁻¹ • S) := (isUnit_sMatrix_over k r hm).smul (Units.mk0 δ nz)⁻¹
  (vacuumTorusOperators k hu.unit).toLinearEquiv

variable (hm : r.IsModular k) {δ : k}
  (hδ : δ ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)

theorem vacuumTorusCoordinates_exchange (x : V) :
    e (handleExchange k r hm hδ x) = (δ⁻¹ • S) *ᵥ e x := by
  exact (e).apply_symm_apply _

theorem handleExchange_entry (i j : L) :
    e (handleExchange k r hm hδ (handleBasis k j)) i = S i j / δ := by
  rw [vacuumTorusCoordinates_exchange, vacuumTorusCoordinates_basis, mulVec_single_one]
  change δ⁻¹ * S i j = _
  rw [div_eq_mul_inv, mul_comm]

theorem handleExchange_longitude (a : L) (x : V) :
    handleExchange k r hm hδ (handleLongitude k a x) =
      handleExchange k r hm hδ x ≫ handleEncircling k r a := by
  apply (e).injective
  rw [vacuumTorusCoordinates_exchange, vacuumTorusCoordinates_longitude,
    vacuumTorusCoordinates_encircling, vacuumTorusCoordinates_exchange, Matrix.toLin'_apply,
    mulVec_mulVec, mulVec_mulVec, smul_mul_assoc, mul_smul_comm,
    show S * labelMatrix k a = hopfDiagonal k r a * S from sMatrix_mul_fusionMatrix_over k r a]

theorem handleExchange_encircling (a : L) (x : V) :
    handleExchange k r hm hδ (x ≫ handleEncircling k r a) =
      handleLongitude k (fusionDualClass k a) (handleExchange k r hm hδ x) := by
  apply (e).injective
  rw [vacuumTorusCoordinates_exchange, vacuumTorusCoordinates_encircling,
    vacuumTorusCoordinates_longitude, vacuumTorusCoordinates_exchange, Matrix.toLin'_apply,
    mulVec_mulVec, mulVec_mulVec, smul_mul_assoc, mul_smul_comm,
    sMatrix_mul_hopfDiagonal_over]


/-- A compatible change of meridian and longitude on the closed torus
exists exactly for modular ribbon categories. -/
theorem isModular_iff_handleExchange :
    r.IsModular k ↔ ∃ A : (V) ≃ₗ[k] (V),
      (∀ a x, A (handleLongitude k a x) = A x ≫ handleEncircling k r a) ∧
      (∀ a x, A (x ≫ handleEncircling k r a) = handleLongitude k (fusionDualClass k a) (A x)) := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (D) two_pos
    exact ⟨handleExchange k r h hz, handleExchange_longitude k r h hz,
      handleExchange_encircling k r h hz⟩
  · rintro ⟨A, h, -⟩
    refine isModular_of_handleExchange k r A.toLinearMap A.injective fun a => ?_
    rw [← handleLongitude_vacuum]
    exact h _ _

end CatLib.ModularFunctor
