/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:13:07 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BraidedMassField

/-! # Signed modular orthogonality when two systems of weights separate the simples -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
local notation "F" => fusionGlobalFPDim (C := C) ℂ

open IntermediateField
open scoped IntermediateField
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "o" => (fusionUnitClass (C := C) ℂ)
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois

variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]

variable (C) in
/-- A common row of identical weight in both tables determines the simple label. -/
def SeparatedMasses : Prop :=
  ∀ i j : I, perronMass C i = perronMass C j → signedMass C i = signedMass C j → i = j

variable (sep : SeparatedMasses C)

include sep in
omit [Fintype (SimpleClass (Cover C))] in
theorem dual_of_separated (i : I) : fusionDualClass ℂ i = i := by
  refine sep _ _ ?_ ?_
  · rw [perronMass,perronMass,fusionFPDim_iso ℂ (fusionDualClassRepIso ℂ i),fusionFPDim_dual_rep]
  · rw [signedMass,signedMass,simpleDimension_dual]

include sep in
theorem signedRow_mem (i j : I) : signedRow nd i j ∈ K := by
  refine mem_of_stabilizer (K) (signedRow_integral nd i j).tower_top ?_
  intro σ fixed
  rw [signedRow_action]
  have same : signedPerm nd σ i = i := by
    apply sep
    · exact Complex.ofReal_injective
        ((perronMass_action nd σ i).symm.trans (fixed _ (perronMass_mem nd i)))
    · exact (signedMass_action nd σ i).symm.trans (fixed _ (signedMass_mem i))
  rw [same]


include sep

theorem signedS_mem (i j : I) : signedS nd i j ∈ K := by
  rw [signedS_row]
  exact mul_mem (signedRow_mem nd sep i j) (simpleDimension_mem_field i)

theorem signedRow_conjugate (i j : I) : conj (signedRow nd i j) = signedRow nd i j := by
  rw [← signedRow_dual,dual_of_separated sep]

theorem signedRow_sq_sum (i : I) :
    ∑ j, signedRow nd i j ^ 2 = (signedMass C i)⁻¹ := by
  simpa only [signedRow_conjugate nd sep,pow_two] using signedRow_norm nd i

theorem signedRow_pair_zero {i j : I} (ne : i ≠ j) :
    ∑ t, signedRow nd i t * signedRow nd j t = 0 := by
  simpa only [signedRow_conjugate nd sep] using signedRow_orth nd ne

theorem signedS_square (i j : I) :
    ∑ t, signedS nd i t * signedS nd t j = if i = j then signedGlobal C else 0 := by
  calc
    _ = (∑ t, signedRow nd i t * signedRow nd j t) *
        (simpleDimension C i * simpleDimension C j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [signedS_symm nd t j,signedS_row,signedS_row]
      ring
    _ = _ := by
      split
      · next h =>
          subst j
          simp_rw [← sq,signedRow_sq_sum nd sep,signedMass,inv_div]
          exact div_mul_cancel₀ _ (pow_ne_zero _ (simpleDimension_ne _))
      · next h => rw [signedRow_pair_zero nd sep h,zero_mul]

end CatLib.IntrinsicSphericalization
