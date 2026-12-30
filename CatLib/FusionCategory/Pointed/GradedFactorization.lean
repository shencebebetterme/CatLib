/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:11:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PointedNeutral
public import CatLib.FusionCategory.Grading.UnitDegrees
public import CatLib.FusionCategory.Pointed.CentralUnits
public import CatLib.FusionCategory.MugerIntersection

/-! # Detecting the pointed Müger factor by universal degrees

The kernel of degree on invertible objects consists of the invertibles
in the neutral component. For the universal grading of a nondegenerate
braided category this is the radical of the self-braiding form. In
particular a pointed factor splits off precisely when every degree has
an invertible representative.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses PointedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]

theorem FusionGrading.unitDegree_ker (γ : FusionGrading k C G) :
    γ.unitDegree.ker = γ.neutralClasses.unitSubgroup := by
  ext x
  obtain ⟨X,h,rfl⟩ := IsTensorInvertible.exists_rep x
  let := FusionCategory.simpleUnit (C := C) k
  let := h.simple
  rw [MonoidHom.mem_ker,unitDegree_classOf,γ.neutralClasses.classOf_mem_unitSubgroup h]
  have e := SimpleClass.repOfIso X
  exact ⟨fun q => γ.neutralClasses.property.prop_of_iso e
      ((γ.neutralClasses.simple_rep (SimpleClass.of X)).mpr q),
    fun q => (γ.neutralClasses.simple_rep (SimpleClass.of X)).mp
      (γ.neutralClasses.property.prop_of_iso e.symm q)⟩

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "P" => invertibles k C
local notation "Q" => fusionForm k C
local notation "γ" => fusionUniversalGrading k C

/-- A pointed factor splits off exactly when its self-braiding form is metric.
The ambient braiding may be degenerate. -/
theorem pointed_product_iff_metric :
    letI := finiteUnits k C
    TensorCategory.IsDeligneProduct k (P).multiplication ↔ (Q).IsMetric := by
  let := finiteUnits k C
  exact (P).isDeligneProduct_multiplication_iff.trans (invertibles_nondegenerate_iff_metric k)

variable (nd : IsMugerNondegenerate C)
include nd

/-- Splitting is also detected by the absence of nontrivial invertibles
in the neutral component. -/
theorem pointed_product_iff_perfect :
    TensorCategory.IsDeligneProduct k (P).multiplication ↔
      Subsingleton (Skeleton (γ).neutralClasses.Category)ˣ := by
  rw [(P).isDeligneProduct_multiplication_iff,← centralizer_invertibles k nd,
    invertibles_centralizer_perfect_iff]

/-- The obstruction to injectivity on invertibles is exactly the radical. -/
theorem universal_unitDegree_ker :
    letI := finiteUnits k C
    (γ).unitDegree.ker = (Q).radical := by
  let := finiteUnits k C
  rw [FusionGrading.unitDegree_ker,← centralizer_invertibles k nd,
    pointed_centralizer_units k]

/-- Counting the nonempty pointed fibers of the universal grading. -/
theorem card_unitDegree_range :
    letI := finiteUnits k C
    Nat.card (Q).radical * Nat.card (γ).unitDegree.range =
      Nat.card (fusionUniversalGradingGroup k C) := by
  let := finiteUnits k C
  rw [← universal_unitDegree_ker k nd,Subgroup.card_ker_mul_card_range,
    card_universalGradingGroup_eq_card_units k nd]

/-- Equivalently, restriction of universal degree to the invertibles is
an isomorphism. -/
theorem pointed_product_iff_unitDegree :
    TensorCategory.IsDeligneProduct k (P).multiplication ↔
      Function.Bijective (γ).unitDegree := by
  let := finiteUnits k C
  let := fusionUniversalGradingGroup_finite k C
  rw [pointed_product_iff_metric,PreMetricForm.isMetric_iff_radical_eq_bot,
    ← universal_unitDegree_ker k nd,MonoidHom.ker_eq_bot_iff,
    Nat.bijective_iff_injective_and_card,card_universalGradingGroup_eq_card_units k nd,
    and_iff_left rfl]

/-- Surjectivity already suffices. -/
theorem pointed_product_iff_surjective :
    TensorCategory.IsDeligneProduct k (P).multiplication ↔
      Function.Surjective (γ).unitDegree := by
  let := finiteUnits k C
  let := fusionUniversalGradingGroup_finite k C
  rw [pointed_product_iff_unitDegree k nd,Nat.bijective_iff_surjective_and_card,
    card_universalGradingGroup_eq_card_units k nd,and_iff_left rfl]

/-- The universal neutral component is nondegenerate exactly when the
pointed part is nondegenerate. -/
theorem nondegenerate_neutral_iff :
    IsMugerNondegenerate (γ).neutralClasses.Category ↔ IsMugerNondegenerate (P).Category := by
  rw [← centralizer_invertibles k nd]
  refine ⟨fun h => ?_,fun h => ((P).nondegenerate_centralizer_iff h).mpr nd⟩
  have z := ((P).centralizer.nondegenerate_centralizer_iff h).mpr nd
  rwa [(P).doubleCentralizer_of_ambient_nondegenerate nd] at z

end CatLib
