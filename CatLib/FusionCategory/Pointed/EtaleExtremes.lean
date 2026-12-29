/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:49:29 +08:00
-/
module

public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.FusionCategory.Pointed.EtaleClassification
public import CatLib.FusionCategory.Pointed.EtaleCondensation
public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.GroupTheory.PreMetricInterval

/-! # Anisotropic, maximal and Lagrangian pointed condensations

Complete anisotropy agrees with anisotropy of the intrinsic quadratic map.
Maximal support gives an anisotropic local category, even in a degenerate
ambient category. For metric forms the Lagrangian condition is exactly
self-orthogonality with equality.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C]
local notation "Q" => fusionForm k C

namespace IsConnectedEtaleAlgebraObject
variable {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)

/-- The unit algebra corresponds to the trivial subgroup. -/
theorem trivial_iff_support_eq_bot :
    Nonempty (Mon.trivial C ≅ Mon.mk A) ↔ ha.invertibleSupport = ⊥ := by
  rw [← bot_eq_of_iff ha, ← Subgroup.card_eq_one]
  constructor
  · intro eq
    have d := congrArg fpDim eq
    rw [fpDim_bot,fpDim_of,ha.fpDim_invertibleSupport] at d
    exact_mod_cast d.symm
  · intro d
    by_contra ne
    have lt := strictMono_fpDim (lt_of_le_of_ne bot_le ne)
    rw [fpDim_bot,fpDim_of,ha.fpDim_invertibleSupport,d,Nat.cast_one] at lt
    exact lt_irrefl _ lt

/-- The numerical Lagrangian criterion does not require nondegeneracy. -/
theorem lagrangian_iff_card :
    IsLagrangianAlgebra k A ↔ Nat.card ha.invertibleSupport ^ 2 = Nat.card (Skeleton C)ˣ := by
  rw [IsLagrangianAlgebra, and_iff_right ha, ha.fpDim_invertibleSupport,
    ← (pointed_iff_card_units k).mp (inferInstance : PointedTensorCategory k C).pointed]
  exact_mod_cast Iff.rfl

/-- The local category has rank one exactly if the support equals its
orthogonal complement. -/
theorem rank_one_iff_support_eq_perp :
    letI := finiteUnits k C
    Nat.card (SimpleClass (LocalModules A)) = 1 ↔
      ha.invertibleSupport = (Q).perp ha.invertibleSupport := by
  let := finiteUnits k C
  have h := ha.invertibleSupport_isIsotropic
  let := ha.1.1
  rw [ha.rank_localModules]
  constructor
  · intro one
    have sz := h.card_reduction_mul
    rw [one, one_mul] at sz
    exact Subgroup.eq_of_le_of_card_ge h.le_perp sz.ge
  · intro eq
    have sz := h.card_reduction_mul
    have e := congrArg (fun H : Subgroup (Skeleton C)ˣ => Nat.card H) eq
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (sz.trans (e.symm.trans (one_mul _).symm))

variable [CharZero k]

/-- For a nondegenerate ambient category the dimension condition is
equivalent to equality with the orthogonal complement. -/
theorem lagrangian_iff_support_eq_perp (nd : IsMugerNondegenerate C) :
    letI := finiteUnits k C
    IsLagrangianAlgebra k A ↔ ha.invertibleSupport = (Q).perp ha.invertibleSupport := by
  let := finiteUnits k C
  have h := ha.invertibleSupport_isIsotropic
  have sz := ((metric_iff_muger k C).mpr nd).card_perp_mul ha.invertibleSupport
  rw [ha.lagrangian_iff_card, pow_two, ← sz]
  constructor
  · intro e
    exact Subgroup.eq_of_le_of_card_ge h.le_perp (Nat.eq_of_mul_eq_mul_right Nat.card_pos e).ge
  · intro e
    exact congrArg (fun H : Subgroup (Skeleton C)ˣ => Nat.card ha.invertibleSupport * Nat.card H)
      e |>.trans (Nat.mul_comm _ _)

end IsConnectedEtaleAlgebraObject

variable [CharZero k]

/-- Every connected étale algebra is trivial exactly when there is no
nonidentity invertible class with trivial self-crossing. -/
theorem PointedBraiding.completelyAnisotropic_iff :
    letI := finiteUnits k C
    IsCompletelyAnisotropic k C ↔ (Q).asQuadraticMap.Anisotropic := by
  let := finiteUnits k C
  rw [completelyAnisotropic_iff_subsingleton, PreMetricForm.anisotropic_iff_subsingleton]
  exact supportOrderIso.toEquiv.subsingleton_congr

/-- Inclusion-maximal connected étale algebras are exactly those whose
local module category is completely anisotropic. -/
theorem IsConnectedEtaleAlgebraObject.isMax_iff_local_anisotropic {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) :
    letI := ha.1.1
    letI := ha.localPointedFusion
    IsMax (of ha) ↔ IsCompletelyAnisotropic k (LocalModules A) := by
  let := ha.1.1
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k C
  let := finiteUnits k (LocalModules A)
  have h := ha.invertibleSupport_isIsotropic
  rw [← supportOrderIso.isMax_apply, completelyAnisotropic_iff]
  refine h.isMax_iff_anisotropic.trans ?_
  rw [PreMetricForm.anisotropic_iff_subsingleton, PreMetricForm.anisotropic_iff_subsingleton]
  exact (h.reduction.isotropicCongr (fusionForm k (LocalModules A))
    ha.localReductionEquiv ha.localReductionEquiv_q).toEquiv.subsingleton_congr

end CatLib
