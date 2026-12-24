/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:29:30 +08:00
-/
import papers.P2019_Liu_Palcoux_Wu_FusionBialgebras.Main

/-! # Longo–Rehren models and the categorical Schur criterion -/

noncomputable section
open CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

open CategoryTheory

example [FiniteDimensional ℂ A] {P : FusionBialgebra I A} (h : P.Subfactorizable) :
    P.DualSchur ∧ P.Young 1 ∧ P.DualYoung ∧ P.endpoint = 1 :=
  ⟨h.dualSchur,h.young,h.dualYoung,P.endpoint_eq_one h.multiplicative⟩

universe v u
example {C : Type u} [Category.{v} C] [UnitaryFusionCategory C]
    {K : Type*} [Ring K] {B : BasedRingData I K} (Q : Categorification B ℂ C) :
    let := B.integralStar
    let := BasedRingData.complexStarModule (A := K)
    FusionBialgebra.Subfactorizable.{v,max 1 u} (B.fusionBialgebra Q.isUnital) ∧
      (B.fusionBialgebra Q.isUnital).PositiveDiagonal :=
  by
    let := B.integralStar
    let := BasedRingData.complexStarModule (A := K)
    exact ⟨Q.subfactorizable,Q.subfactorizable.positiveDiagonal⟩

example (G : Type) [Group G] [Finite G] (h : Group.IsPerfect G) :
    Nat.card (FiniteGroupRepresentations.LineClasses G) = 1 :=
  (FiniteGroupRepresentations.perfect_iff_lineClass_count G).mp h

#print axioms QuantumSchur.convolution_square
#print axioms QuantumSchur.positive
#print axioms QuantumSchur.convolution_mono
#print axioms QuantumSchur.convolution_iso
#print axioms QuantumSchur.convolution_ne_zero
#print axioms QuantumSchur.disconnected
#print axioms QuantumSchur.exists_pair
#print axioms QuantumSchur.canonical_iff
#print axioms QuantumSchur.Coordinates.canonical_multiplicative
#print axioms QuantumSchur.scaled_counterexample
#print axioms LongoRehren.algebra
#print axioms LongoRehren.unit_isometry
#print axioms LongoRehren.frobenius
#print axioms LongoRehren.special
#print axioms LongoRehren.normalized
#print axioms LongoRehren.projection_orthogonal
#print axioms LongoRehren.multiplication_onb
#print axioms LongoRehren.grothendieckModel
#print axioms Categorification.subfactorizable
#print axioms LongoRehren.printed_unit
#print axioms LongoRehren.printed_mul
#print axioms LongoRehren.printed_iff
#print axioms LongoRehren.normalized_equivalence
#print axioms FusionBialgebra.Subfactorizable.multiplicative
#print axioms FusionBialgebra.Subfactorizable.positiveDiagonal
#print axioms FusionBialgebra.Subfactorizable.dualSchur
#print axioms FusionBialgebra.Subfactorizable.young
#print axioms FusionBialgebra.Subfactorizable.dualYoung
#print axioms FusionCenter.annularAverage_central
#print axioms Unitary.unitarise_center
#print axioms Unitary.transfer_adjoint
#print axioms Unitary.transfer_coefficient_tensor
#print axioms Categorification.central_positiveRow
#print axioms Categorification.positiveRow_central
#print axioms Categorification.unitaryFusion_positiveDiagonal
#print axioms Categorification.unitaryFusion_dualYoung
#print axioms Categorification.unitaryFusion_dualSchur
#print axioms no_unitary_categorification
#print axioms Categorification.unitary_triple_integral
#print axioms BasedRingData.coeff_square_sum
#print axioms BasedRingData.coeff_le_ratio
#print axioms BasedRingData.coeff_rpow
#print axioms BasedRingData.coeff_le_min
#print axioms BasedRingData.coeff_overlap
#print axioms FourierPair.SelfDual.S_conjugate_power
#print axioms FourierPair.SelfDual.S_lower_power
#print axioms FourierPair.SelfDual.S_entry
#print axioms FusionBialgebra.dualSchur_iff_irreducible
#print axioms BasedRingData.dualSchur_iff_irreducible
#print axioms BasedRingData.matrix_moment_nonneg
#print axioms BasedRingData.dualSchur_iff
#print axioms Categorification.unitary_dualSchur
#print axioms no_unitaryRibbon_categorification
#print axioms FiniteGroupRepresentations.lineClass_count
#print axioms FiniteGroupRepresentations.perfect_iff_lineClass_count
