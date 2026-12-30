/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:09:51 +08:00
-/
module

import CatLib.FusionCategory.Grading.CondensableTower
import CatLib.FusionCategory.Grading.EtaleNeutralSupport
import CatLib.CategoryTheory.Abelian.DominantComposite

/-! # Graded indices and successive condensation -/

open CategoryTheory CatLib
open CatLib.CondensableAlgebraClass

section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading k C G)
    {A B : C} [MonObj A] [MonObj B] (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B)

example (f : A ⟶ B) [IsMonHom f] {m n : ℕ}
    (a : fusionFPDim k A = m) (b : fusionFPDim k B = n) :
    m * (ha.degreeSupport γ).relIndex (hb.degreeSupport γ) ∣ n :=
  degreeIndex_mul_fpDim_dvd γ ((of_le_of_iff ha hb).mpr ⟨f,inferInstance⟩) a b

example (f : A ⟶ B) [IsMonHom f] (h : ha.degreeSupport γ < hb.degreeSupport γ)
    (t : fusionFPDim k (γ.homogeneousPart 1 A).obj < fusionFPDim k (γ.homogeneousPart 1 B).obj) :
    4 ≤ fusionFPDim k B / fusionFPDim k A :=
  four_le_fpIndex γ ((of_le_of_iff ha hb).mpr ⟨f,inferInstance⟩) h t
end

#print axioms ThinSkeleton.orderHom
#print axioms IsDominant.comp
#print axioms IsDominant.postcomp_iff_iso
#print axioms SupportedPart.adjunction
#print axioms FusionGrading.component_iff_homogeneousPart_fpDim
#print axioms FusionGrading.homogeneousPart_fpDim_pullback
#print axioms IsConnectedEtaleAlgebraObject.localGrading
#print axioms IsConnectedEtaleAlgebraObject.localDegree_iff
#print axioms IsConnectedEtaleAlgebraObject.fpDim_local_graded_carrier
#print axioms IsConnectedEtaleAlgebraObject.pointed_of_degreeSupport_card_eq
#print axioms IsConnectedEtaleAlgebraObject.fpDim_eq_card_mul_invertibleSupport
#print axioms IsConnectedEtaleAlgebraObject.fpDim_of_prime_neutral_invertibles
#print axioms LocalModules.Sequential.ambient_degreeSupport
#print axioms LocalModules.Sequential.card_ambient_degreeSupport
#print axioms LocalModules.Sequential.ambient_neutral_fpDim
#print axioms LocalModules.Sequential.relative_degreeSupport_normal
#print axioms LocalModules.Sequential.degreeEquiv_mk
#print axioms LocalModules.Sequential.fpDim_flattenLocal_homogeneous
#print axioms LocalModules.Sequential.component_flattenLocal_iff
#print axioms degreeSupport
#print axioms componentWeight
#print axioms degreeSupport_fromExtension
#print axioms degreeIndex_of
#print axioms neutralIndex_of
#print axioms neutralIndex_isIntegral
#print axioms neutralIndex_gap
#print axioms degreeIndex_dvd
#print axioms degreeIndex_mul_fpDim_dvd
#print axioms fpIndex_eq_degreeIndex_mul_neutralIndex
#print axioms four_le_fpIndex
#print axioms pow_length_add_simultaneous_le_fpIndex
