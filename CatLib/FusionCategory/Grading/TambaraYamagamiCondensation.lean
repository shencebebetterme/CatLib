/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:45:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.AdjointConstituents
public import CatLib.FusionCategory.Grading.TambaraYamagamiLines
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization
public import CatLib.FusionCategory.Pointed.LocalInduction
public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.TensorCategory.Module.FreeDominant

/-! # Condensation with generalized Tambara–Yamagami rules

An algebra reaching the odd component has the same dimension there
as in the neutral component. Its module category is pointed and the
invertible classes, both ordinary and local, are explicit quotients.
The arguments allow degenerate braidings and arbitrary multiplicities
in the odd component.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A)
local notation "F" => Monad.free (rightModuleMonad A)
local notation "φ" => Units.map (Skeleton.monoidHom F)
local notation "U" => (Skeleton C)ˣ
local notation "V" => (Skeleton (RightModules A))ˣ
local notation "L" => LocalModules A

namespace HasGeneralizedTambaraYamagamiRules
variable (h : HasGeneralizedTambaraYamagamiRules C)
include ha h

theorem pointed_modules_of_odd_support (odd : ¬ pointedSubcategory A) :
    IsPointedTensorCategory (C := RightModules A) ∧ Function.Surjective (φ) := by
  let := SimpleClass.fintype k C
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  have e : ∃ i : SimpleClass C, ¬ IsTensorInvertible i.rep ∧ ∃ f : i.rep ⟶ A, f ≠ 0 := by
    by_contra! z
    apply odd
    rw [← ClosedSimpleClasses.invertibles_property k C]
    intro i hi
    obtain ⟨f,hf⟩ := hi
    by_contra n
    exact hf (z i n f)
  obtain ⟨i,ni,u⟩ := e
  apply h.pointed_of_unit_occurs k (F) (RightModules.free_dominant ha.1.2) ni
  exact (TensorConstituents.occurs_unit_iff k (rightModuleMonad A).adj i).mpr u

theorem pointed_local_of_odd_support (odd : ¬ pointedSubcategory A) :
    IsPointedTensorCategory (C := L) :=
  ha.pointed_local_of_pointed_right (h.pointed_modules_of_odd_support ha odd).1

theorem units_of_nonpointed_modules (np : ¬ IsPointedTensorCategory (C := RightModules A)) :
    Function.Surjective (φ) := by
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  exact h.units_surjective_of_nonpointed k (F) (RightModules.free_dominant ha.1.2) np

theorem pointed_support_of_nonpointed_modules
    (np : ¬ IsPointedTensorCategory (C := RightModules A)) :
    pointedSubcategory A :=
  by_contra fun odd => np (h.pointed_modules_of_odd_support ha odd).1

omit [IsCommMonObj A] in
/-- Even and odd parts have equal FP dimension when both are present. -/
theorem fpDim_of_odd_support (odd : ¬ pointedSubcategory A) :
    fusionFPDim k A = 2 * Nat.card ha.invertibleSupport := by
  let := ha.1.1
  let := SimpleClass.fintype k C
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := finiteUnits k C
  obtain ⟨pt,surj⟩ := h.pointed_modules_of_odd_support ha odd
  let := Finite.of_surjective _ surj
  have c : Nat.card (U) = Nat.card (V) * Nat.card ha.invertibleSupport := by
    rw [ha.invertibleSupport.card_eq_card_quotient_mul_card_subgroup,
      Nat.card_congr (ha.rightUnitsEquiv surj).toEquiv]
  have e := RightModules.globalFPDim k A ha
  rw [← (pointed_iff_card_units k).mp pt,h.global_eq_twice_pointed k,
    ClosedSimpleClasses.fpDim_invertibles,c,Nat.cast_mul] at e
  have p : 0 < fusionFPDim k A := fusionFPDim_pos_of_nonzero k A ha.not_isZero
  apply mul_left_cancel₀ (show (Nat.card (V) : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [(eq_div_iff p.ne').mp e]
  ring

omit [IsCommMonObj A] in
theorem odd_support_iff :
    ¬ pointedSubcategory A ↔ fusionFPDim k A = 2 * Nat.card ha.invertibleSupport := by
  refine ⟨h.fpDim_of_odd_support ha,fun e p => ?_⟩
  have q := fusionFPDim_pos_of_nonzero k A ha.not_isZero
  rw [← ha.fpDim_of_pointed p] at e
  linarith

omit [IsCommMonObj A] in
/-- The two summand types contribute equal mass, with no restriction
on how many different odd simples occur. -/
theorem odd_mass [Fintype (SimpleClass C)] (odd : ¬ pointedSubcategory A) :
    (∑ i : {i : SimpleClass C // ¬ IsTensorInvertible i.rep},
      (Module.finrank k (i.val.rep ⟶ A) : ℝ) * fusionFPDim k i.val.rep) =
        Nat.card ha.invertibleSupport := by
  have e := h.fpDim_of_odd_support ha odd
  rw [ha.fpDim_eq_card_add] at e
  linarith


/-- With an odd summand every local simple comes from a centralizing
line, up to the support of the algebra. -/
def local_equiv_of_odd_support (odd : ¬ pointedSubcategory A) :
    (centralizingUnits A) ⧸ ha.invertibleSupport.subgroupOf (centralizingUnits A) ≃*
      (Skeleton L)ˣ :=
  ha.localUnitsEquiv (h.pointed_modules_of_odd_support ha odd).2

/-- The local category is pointed, with dimension the index of the
support in the group of centralizing lines. -/
theorem local_dimension_of_odd_support (odd : ¬ pointedSubcategory A) :
    letI := LocalModules.braidedFusion k A ha
    fusionGlobalFPDim (C := L) k * Nat.card ha.invertibleSupport =
      Nat.card (centralizingUnits A) := by
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  rw [← (pointed_iff_card_units k).mp (h.pointed_local_of_odd_support ha odd),
    ← Nat.card_congr (h.local_equiv_of_odd_support ha odd).toEquiv,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe ha.support_le_centralizingUnits).toEquiv,
    ← Nat.cast_mul,← Subgroup.card_eq_card_quotient_mul_card_subgroup]

/-- In the other direction, a nonpointed module quotient still has
generalized Tambara–Yamagami rules. -/
theorem generalized_right_of_nonpointed
    (np : ¬ IsPointedTensorCategory (C := RightModules A)) :
    letI := RightModules.rigid k A ha.1.2
    letI := RightModules.fusion k A ha
    HasGeneralizedTambaraYamagamiRules (RightModules A) := by
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  exact h.of_dominant k (F) (RightModules.free_dominant ha.1.2) np

/-- In the nonpointed quotient case the pre-metric reduction of the
source lines computes *all* local lines. -/
def local_reduction_of_nonpointed (np : ¬ IsPointedTensorCategory (C := RightModules A)) :
    letI := finiteUnits k C
    (fusionForm k C).Reduction ha.invertibleSupport ≃* (Skeleton L)ˣ :=
  ha.localUnitsReduction (h.pointed_support_of_nonpointed_modules ha np)
    (h.units_of_nonpointed_modules ha np)

theorem local_reduction_of_nonpointed_q
    (np : ¬ IsPointedTensorCategory (C := RightModules A)) :
    letI := finiteUnits k C
    letI := LocalModules.braidedFusion k A ha
    letI := finiteUnits k L
    ∀ x, (fusionForm k L).q (h.local_reduction_of_nonpointed ha np x) =
      ha.invertibleSupport_isIsotropic.reduction.q x :=
  ha.localUnitsReduction_q (h.pointed_support_of_nonpointed_modules ha np)
    (h.units_of_nonpointed_modules ha np)

omit h in
theorem nonpointed_modules_of_nonintegral
    (irr : ¬ IsIntegralFusion (C := C) k) :
    ¬ IsPointedTensorCategory (C := RightModules A) := by
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  intro p
  exact irr ((integral_iff_of_dominant k (F)
    (RightModules.free_dominant ha.1.2)).mpr (integral_of_pointed k p))

omit [IsCommMonObj A] in
/-- A nonintegral generalized Tambara–Yamagami category has no
connected étale algebra outside its pointed part. -/
theorem pointed_support_of_nonintegral (irr : ¬ IsIntegralFusion (C := C) k) :
    pointedSubcategory A :=
  letI := ha.1.1
  h.pointed_support_of_nonpointed_modules ha (nonpointed_modules_of_nonintegral ha irr)

end HasGeneralizedTambaraYamagamiRules
end CatLib
