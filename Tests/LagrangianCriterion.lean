/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:14:35 +08:00
-/
module

import CatLib.FusionCategory.Dimension.LagrangianCriterion
import CatLib.TensorCategory.GlobalDim.Theorems
import CatLib.FusionCategory.Dimension.CondensationIndex

/-! # Local modules of a Lagrangian algebra

The dimension test is unchanged when the right duals on the module
category are chosen separately. A nonunit simple rules out the test.
-/

open CatLib CategoryTheory MonoidalCategory Limits CatLib.TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts

universe v u
variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

include nd

example :
    letI := h.1.1
    letI := LocalModules.braidedFusion k A h
    AdmitsFusion k (RightModules A) ∧ AdmitsFusion k (LocalModules A) ∧ globalDim k C ≠ 0 ∧
      ∀ [RightRigidCategory (RightModules A)], globalDim k (RightModules A) ≠ 0 ∧
        (∀ θ : 𝟭 C ≅ 𝟭 C, IsPremodular k θ → θ.hom.app A = 𝟙 A →
          ribbonScalarDim k θ A = globalDim k C / globalDim k (RightModules A)) ∧
        ((globalDim k C / globalDim k (RightModules A)) ^ 2 = globalDim k C ↔
          ∀ M : LocalModules A, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ (LocalModules A)),
            Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt)) := by
  let := h.1.1
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := AdmitsFusion.ofExisting k (RightModules A)
  refine ⟨inferInstance, AdmitsFusion.ofExisting k _, FusionCategory.intrinsicDim_ne_zero k C, ?_⟩
  intro R
  exact ⟨globalDim_ne_zero_proved k _, RightModules.ribbonScalarDim_eq_index k A h nd,
    (LocalModules.intrinsicIndex_iff_vec k A h nd).trans
    (LocalModules.vec_iff_unit_bicones k A h nd)⟩

example (i : SimpleClass (LocalModules A)) :
    letI := h.1.1
    letI := LocalModules.braidedFusion k A h
    letI := (LocalModules.braidedFusion k A h).rigid
    i ≠ fusionUnitClass k → ∀ [RightRigidCategory (RightModules A)],
      (globalDim k C / globalDim k (RightModules A)) ^ 2 ≠ globalDim k C := by
  let := h.1.1
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  intro hi R
  exact (LocalModules.intrinsicIndex_iff_vec k A h nd).not.mpr
    ((LocalModules.not_vec_iff_exists_nonunit k A h nd).mpr ⟨i, hi⟩)

#print axioms TensorCategory.globalDim_eq_of_rightRigid
#print axioms isSumOfTensorUnits_iff_bicone
#print axioms isLagrangianAlgebra_iff_local_rank_one
#print axioms isLagrangianAlgebra_iff_local_isBraidedEquivalent
#print axioms LocalModules.intrinsicIndex_iff_vec
#print axioms LocalModules.vec_iff_unit_bicones
#print axioms LocalModules.not_vec_iff_exists_nonunit
