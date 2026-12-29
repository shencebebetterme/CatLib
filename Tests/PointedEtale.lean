/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:37:33 +08:00
-/
import CatLib.FusionCategory.Pointed.CondensationStages
import CatLib.FusionCategory.Pointed.EtaleExtremes
import CatLib.FusionCategory.Dimension.LagrangianCriterion

/-! # Pointed condensation from existence through the local model -/

open CategoryTheory MonoidalCategory CatLib CatLib.PointedBraiding
open CatLib.CondensableAlgebraClass CatLib.AbelianThreeCocycle
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C]

example [CharZero k] (H : Subgroup (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (fusionForm k C).IsIsotropic H →
      ∃ A : C, ∃ _ : MonObj A, ∃ ha : IsConnectedEtaleAlgebraObject k A,
        ha.invertibleSupport = H ∧ fusionFPDim k A = Nat.card H ∧
          ∀ B : C, ∀ [MonObj B], ∀ hb : IsConnectedEtaleAlgebraObject k B,
            Nonempty (Mon.mk A ≅ Mon.mk B) ↔ H = hb.invertibleSupport := by
  let := finiteUnits k C
  intro h
  obtain ⟨A,m,ha,rfl⟩ := (exists_etale_iff k H).mp h
  exact ⟨A,m,ha,rfl,ha.fpDim_invertibleSupport,fun _ _ hb => ha.iso_iff_invertibleSupport_eq hb⟩

variable {A : C} [MonObj A] [IsCommMonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
include ha

example : letI := finiteUnits k C
    ∃ v : cocycles ((fusionForm k C).Reduction ha.invertibleSupport) kˣ,
      (∀ z, v.val.2 z z = ha.invertibleSupport_isIsotropic.reduction.q z) ∧
      Nonempty (LinearBraidedEquivalence k (LocalModules A)
        (TensorCategory.VecG k (AbelianThreeCocycle.associator v))) := by
  let := finiteUnits k C
  obtain ⟨v,d,E,_⟩ := ha.local_braided_presentation
  exact ⟨v,d,⟨E⟩⟩

example [CharZero k] (nd : IsMugerNondegenerate C) :
    letI := finiteUnits k C
    Nat.card (SimpleClass (LocalModules A)) * Nat.card ha.invertibleSupport ^ 2 =
        Nat.card (SimpleClass C) ∧
      (TensorCategory.IsBraidedEquivalent k (LocalModules A) (FGModuleCat k) ↔
        ha.invertibleSupport = (fusionForm k C).perp ha.invertibleSupport) := by
  let := finiteUnits k C
  let := LocalModules.braidedFusion k A ha
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  constructor
  · rw [ha.rank_localModules, ha.invertibleSupport_isIsotropic.card_reduction_mul_sq
      ((metric_iff_muger k C).mpr nd)]
    exact Nat.card_congr (simpleClassEquivTensorUnits
      (inferInstance : PointedTensorCategory k C).pointed).symm
  · exact (isLagrangianAlgebra_iff_local_isBraidedEquivalent k A ha nd).symm.trans
      (ha.lagrangian_iff_support_eq_perp nd)

variable {B : C} [MonObj B] [IsCommMonObj B] (hb : IsConnectedEtaleAlgebraObject k B)
    (u v : A ⟶ B) [IsMonHom u] [IsMonHom v]
include hb

example [CharZero k] : letI := ha.localPointedFusion
    ha.extensionOrderIso ⟨of hb,(of_le_of_iff ha hb).mpr ⟨u,inferInstance⟩⟩ =
      of (LocalModules.fromExtension_connectedEtale k A v hb) := by
  let := ha.localPointedFusion
  rw [ha.extensionOrderIso_of hb u,of_eq_of_iff]
  exact ha.fromExtension_iso hb u v

omit hb in
example : letI := ha.localPointedFusion
    letI := ha.localPointedFusion.rigid
    Nat.card (SimpleClass (LocalModules (LocalModules.fromExtension u).X)) =
      Nat.card (SimpleClass (LocalModules B)) := by
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  exact Nat.card_congr (SimpleClass.equivOfEquivalence
    (LocalModules.flattenExtension ha u).equiv)

#print axioms PreMetricForm.IsIsotropic.reduction_trans
#print axioms LocalModules.flattenExtension
#print axioms IsConnectedEtaleAlgebraObject.condensation_in_stages
#print axioms CondensableAlgebraClass.classifiedBy_support
#print axioms CondensableAlgebraClass.supportOrderIso
#print axioms IsConnectedEtaleAlgebraObject.local_equivalence_on_cosets
#print axioms IsConnectedEtaleAlgebraObject.local_braided_presentation
#print axioms IsConnectedEtaleAlgebraObject.local_braided_equivalent_iff
#print axioms IsConnectedEtaleAlgebraObject.local_anisotropic_iff_reduction
#print axioms IsConnectedEtaleAlgebraObject.extensionOrderIso_of
