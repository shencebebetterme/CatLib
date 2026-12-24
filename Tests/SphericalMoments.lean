/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:50:04 +08:00
-/
import papers.P20210226_Etingof_Nikshych_Ostrik_UnitaryCategorification.Main

/-! # Matrix positivity, spherical averaging and the Isaacs criteria -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory FusionCenter SphericalCharacter
open scoped ComplexOrder Classical InnerProductSpace TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

section
variable {I A C : Type*} [Ring A] [Fintype I] {B : BasedRingData I A}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : A →+* Module.End ℂ V} (hρ : B.IsStarRepresentation ρ)

example (u : B.IsUnital) (h : B.IsStarRepresentation ρ) (v w : V) :
    0 ≤ ∑ i, ⟪ρ (B.basis i) v,v⟫_ℂ * ⟪ρ (B.basis i) w,w⟫_ℂ :=
  B.binary_moment_nonneg u h h v w

variable [Category* C] [UnitaryFusionCategory C] (Q : Categorification B ℂ C)
include hρ in
example (v : Fin 4 → V) :
    0 ≤ ∑ i, (fusionFPDim ℂ (Q.indices i).rep : ℂ) ^ 2 *
      ∏ j, ⟪v j,ρ (B.basis i) (v j)⟫_ℂ / (fusionFPDim ℂ (Q.indices i).rep : ℂ) :=
  Q.unitary_column_moment_nonneg (fun _ : Fin 4 => ρ) (fun _ => hρ) v

end

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center

include hs in
example (Z : Center C) [Simple Z] [Nontrivial (𝟙_ C ⟶ Z.1)] :
    0 < pivotalDimension ℂ p Z.1 :=
  central_dimension_positive p hs Z

include hs in
example (Z : Fin 3 → Center C) (a : Fin 3 → GrothendieckRing C) :
    let l := List.finRange 3
    let nd : l.Nodup := List.nodup_finRange _
    let ha : ∀ j, j ∈ l := fun j => List.mem_finRange j
    ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 *
        ∏ j, LinearMap.trace ℂ _ (functionalAction p (Z j) (a j * GrothendieckRing.of i.rep)) /
          pivotalDimension ℂ p i.rep =
      SphericalCharacter.globalDim p * LinearMap.trace ℂ _
        (momentOperator Z l nd ha * PiTensorProduct.map (fun j => functionalAction p (Z j) (a j))) :=
  spherical_character_moment p Z _ _ _ hs a

example [BraidedCategory C] (r : RibbonStructure C) :
    IsIsaacsAt r.toBraidingTwist.toPivotal r.isSpherical (1/3) :=
  (ribbon_isaacs r).mono (by norm_num)

example [BraidedCategory C] (r : RibbonStructure C) (hm : r.IsModular ℂ) :
    IsStronglyIsaacs r.toBraidingTwist.toPivotal r.isSpherical :=
  modular_strong r hm

variable [IsMulCommutative (GrothendieckRing C)]

example (h : IsIsaacsAt p hs (1/2)) (X : C) [Simple X] :
    IsIntegral ℤ (SphericalCharacter.globalDim p / pivotalDimension ℂ p X) := by
  simpa only [Rat.cast_one,Complex.cpow_one] using h.frobenius_one X

example (h : IsStronglyIsaacs p hs) : IsFrobeniusAt p 1 :=
  (h.isaacs.mono (show (0 : ℚ) ≤ 1/2 by norm_num)).frobenius_one

end

section
variable (G : Type) [Group G] [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))]

example : ∃ (p : PivotalStructure (FDRep ℂ G)) (hs : p.IsSpherical), IsStronglyIsaacs p hs := by
  obtain ⟨p,hs,_,h,_⟩ := group_ordinary_formula (G := G)
  exact ⟨p,hs,h⟩

end

#print axioms BasedRingData.coeff_square_sum
#print axioms BasedRingData.coeff_le_ratio
#print axioms BasedRingData.coeff_rpow
#print axioms BasedRingData.coeff_le_min
#print axioms BasedRingData.coeff_overlap
#print axioms Codegree.matrix_orthogonality
#print axioms Codegree.matrix_orthogonality_ne
#print axioms Codegree.formal_positive
#print axioms InducedUnit.representationCodegree_positive
#print axioms InducedUnit.representation_orthogonality
#print axioms FusionCenter.coefficient_trace
#print axioms FusionCenter.central_dimension_positive
#print axioms FusionCenter.coefficient_orthogonality
#print axioms SphericalCharacter.mass_eq
#print axioms Categorification.unitary_matrix_moment_nonneg
#print axioms Categorification.unitary_column_moment_nonneg
#print axioms Categorification.unitary_character_moment_nonneg
#print axioms no_unitary_of_matrix_moment
#print axioms Categorification.normalized_character_moment_nonneg
#print axioms BasedRingData.unary_moment_nonneg
#print axioms BasedRingData.binary_moment_nonneg
#print axioms BasedRingData.binary_moment_zero
#print axioms BasedRingData.binary_moment_norm
#print axioms FusionCenter.projectVector
#print axioms FusionCenter.projectFunctional
#print axioms FusionCenter.coefficient_tensor
#print axioms FusionCenter.sphericalAverage_eq
#print axioms FusionCenter.centralVectors
#print axioms FusionCenter.centralFunctionals
#print axioms FusionCenter.spherical_moment
#print axioms FusionCenter.momentOperator_pair
#print axioms FusionCenter.spherical_operator
#print axioms trace_piTensor
#print axioms FusionCenter.spherical_character_moment
#print axioms SphericalCharacter.normalized
#print axioms SphericalCharacter.invariant_pairing
#print axioms SphericalCharacter.row_pivotal
#print axioms SphericalCharacter.rowForm_invariant
#print axioms SphericalCharacter.rowForm_nondegenerate
#print axioms SphericalCharacter.rowBasis
#print axioms SphericalCharacter.character_product
#print axioms SphericalCharacter.character_recursion
#print axioms SphericalCharacter.classDim_integral
#print axioms SphericalCharacter.column
#print axioms SphericalCharacter.IsIsaacsAt.mono
#print axioms SphericalCharacter.value_central
#print axioms SphericalCharacter.braided_isaacs
#print axioms SphericalCharacter.ribbon_isaacs
#print axioms SphericalCharacter.IsFrobeniusAt.mono
#print axioms SphericalCharacter.IsFrobeniusAt.isaacs
#print axioms SphericalCharacter.frobenius_square
#print axioms SphericalCharacter.IsIsaacsAt.frobenius
#print axioms SphericalCharacter.IsIsaacsAt.frobenius_one
#print axioms integral_of_scaled_powers
#print axioms SphericalCharacter.joint_quotient
#print axioms SphericalCharacter.isaacs_of_repeated
#print axioms SphericalCharacter.isaacs_iff_integral_joint
#print axioms SphericalCharacter.IsStronglyIsaacs.isaacs
#print axioms FiniteGroupRepresentations.evaluation_surjective
#print axioms FiniteGroupRepresentations.completion_formula
#print axioms SphericalCharacter.group_classDim
#print axioms SphericalCharacter.group_pivot
#print axioms SphericalCharacter.group_joint
#print axioms SphericalCharacter.group_joint_ordinary
#print axioms SphericalCharacter.group_joint_fixed
#print axioms SphericalCharacter.group_strong
#print axioms SphericalCharacter.group_ordinary_formula
#print axioms SphericalCharacter.modular_classDim
#print axioms SphericalCharacter.modular_invariant
#print axioms SphericalCharacter.modular_joint
#print axioms SphericalCharacter.modular_strong
