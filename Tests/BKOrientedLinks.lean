/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:54:50 +08:00
-/
import CatLib.Modular.ComplexHopfLink
import CatLib.Modular.EncirclingProjector
import CatLib.Modular.OrientedVerlinde
import CatLib.Models.GradedVec.Twist.DoubleGauss

/-! # Orientation and normalization checks for BK Chapter 3 -/

open CatLib CatLib.FusionCenter CategoryTheory MonoidalCategory Matrix
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C) (hm : r.IsModular k)

include hm in
-- In the book's orientation the inverse of the parallel matrix has
-- no extra charge conjugation on the right.
example :
    r.sMatrix k * ((∑ i, ribbonSimpleDimensionOver k r i ^ 2)⁻¹ • hopfLinkMatrix k r) = 1 := by
  rw [mul_smul_comm, sMatrix_mul_hopfLink k r hm, smul_smul,
    inv_mul_cancel₀ (ribbonGlobalDimension_ne_zero_over k r hm), one_smul]

include hm in
-- A scalar normalization gives the genuine positive-twist action.
example {z ζ : k} (hz : z ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2)
    (hζ : ζ ^ 3 = positiveGaussSum k r / z) :
    ((z⁻¹ • hopfLinkMatrix k r) * (ζ⁻¹ • diagonal (twistScalar k r))) ^ 3 =
      dualLabelMatrix (C := C) k := by
  obtain ⟨ρ, hs, ht⟩ := exists_oriented_modular_representation k r hm hz hζ
  rw [← (normalized_hopfLink_relations k r hm hz).1, ← hs, ← ht]
  change ((ρ ModularGroup.S * ρ ModularGroup.T) ^ 3).val = (ρ ModularGroup.S ^ 2).val
  rw [← map_mul, ← map_pow, ← map_pow]
  congr 2
  decide

-- Naturality upgrades the scalar calculation to tensor products.
example (X Y : C) :
    weightedEncircling k r (fun j => twistScalar k r j * ribbonSimpleDimensionOver k r j)
        (X ⊗ Y) = positiveGaussSum k r • r.θ.inv.app (X ⊗ Y) :=
  positive_encircling_obj k r _

#print axioms simple_encircling
#print axioms hopfLink_encircling
#print axioms dualLabelMatrix_twist
#print axioms dualLabelMatrix_hopfLink
#print axioms hopfLinkMatrix_square_gauss
#print axioms hopfLink_twist_cube
#print axioms hopfLink_inverseTwist_cube
#print axioms hopfLink_twist_cube_complex
#print axioms hopfLink_inverseTwist_cube_complex
#print axioms normalized_hopfLink_relations
#print axioms exists_oriented_modular_representation
#print axioms normalized_hopfLink_adjoint_mul
#print axioms twist_adjoint_mul
#print axioms positive_encircling_obj
#print axioms negative_encircling
#print axioms negative_encircling_complex
#print axioms dimension_encircling_pair_ne
#print axioms dimension_encircling_pair
#print axioms hopfLinkEquiv_entry
#print axioms hopfLink_fusion_conjugation
#print axioms hopfLink_verlinde
#print axioms hopfLink_entry_isIntegral
#print axioms anomaly_isOfFinOrder
#print axioms TwistedGradedVec.centerGaussSums
#print axioms TwistedDouble.orientedS_label
