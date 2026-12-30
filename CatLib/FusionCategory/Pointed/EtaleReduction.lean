/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:40:13 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.EtaleModules

/-! # Local induction realizes the isotropic reduction

The free local lines give a surjective homomorphism on invertible classes
with kernel the support. The free cotensorator intertwines crossings,
so the induced group isomorphism preserves the actual self-braiding form.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A)
local notation "T" => rightModuleMonad A
local notation "Q" => fusionForm k C
local notation "P" => PreMetricForm.perp Q (invertibleSupport ha)
local notation "L" => LocalModules A

/-- Tensoring free local lines computes multiplication of orthogonal
labels. -/
def localLineMul :
    letI := finiteUnits k C
    ∀ x y : P, ha.localLine (x*y) ≅ ha.localLine x ⊗ ha.localLine y := by
  let := finiteUnits k C
  intro x y
  exact centralLineMul A ⟨x.val,(ha.centralizingUnits_eq_perp (PointedFusionCategory.mem_pointedSubcategory k A)).ge x.property⟩
    ⟨y.val,(ha.centralizingUnits_eq_perp (PointedFusionCategory.mem_pointedSubcategory k A)).ge y.property⟩

/-- Group homomorphism to the actual invertible classes of local modules. -/
def localInduction :
    letI := finiteUnits k C
    P →* (Skeleton L)ˣ := by
  let := finiteUnits k C
  exact ha.perpInduction (PointedFusionCategory.mem_pointedSubcategory k A)

@[simp] theorem localInduction_val :
    letI := finiteUnits k C
    ∀ x : P, (ha.localInduction x).val = toSkeleton (ha.localLine x) := by
  let := finiteUnits k C
  intro x
  rfl

/-- Kernel on the orthogonal subgroup. -/
theorem localInduction_ker :
    letI := finiteUnits k C
    ha.localInduction.ker = ha.invertibleSupport.subgroupOf P := by
  let := finiteUnits k C
  exact ha.perpInduction_ker (PointedFusionCategory.mem_pointedSubcategory k A)

/-- Surjectivity holds already for an arbitrary pre-metric form. -/
theorem localInduction_surjective :
    letI := finiteUnits k C
    Function.Surjective ha.localInduction := by
  let := finiteUnits k C
  exact ha.perpInduction_surjective (PointedFusionCategory.mem_pointedSubcategory k A) ha.rightUnits_surjective

include ha in
/-- The local fusion category is pointed. -/
theorem pointed_localModules : IsPointedTensorCategory (C := L) := by
  exact ha.pointed_local_of_pointed_right ha.pointed_rightModules

/-- The pointed fusion structure on the original local category. -/
@[instance_reducible] def localPointedFusion : PointedFusionCategory k L := by
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  exact PointedFusionCategory.ofExisting k L ha.pointed_localModules

/-- Simples of the local category are labeled by the orthogonal quotient. -/
def localReductionEquiv :
    letI := finiteUnits k C
    (Q).Reduction ha.invertibleSupport ≃* (Skeleton L)ˣ := by
  let := finiteUnits k C
  exact ha.localUnitsReduction (PointedFusionCategory.mem_pointedSubcategory k A) ha.rightUnits_surjective

@[simp] theorem localReductionEquiv_mk :
    letI := finiteUnits k C
    ∀ x : P, ha.localReductionEquiv (QuotientGroup.mk x) = ha.localInduction x := by
  let := finiteUnits k C
  intro x
  rfl

/-- The self-crossing acts by the original scalar on each free local
line. This uses the actual braiding on the balanced tensor product. -/
theorem localLine_braiding :
    letI := finiteUnits k C
    ∀ x : P, (β_ (ha.localLine x) (ha.localLine x)).hom = ((Q).q x.val : k) • 𝟙 _ := by
  let := finiteUnits k C
  intro x
  exact centralLine_braiding k A ⟨x.val,(ha.centralizingUnits_eq_perp (PointedFusionCategory.mem_pointedSubcategory k A)).ge x.property⟩

/-- The group isomorphism given by free induction is an isometry. -/
theorem localReductionEquiv_q :
    letI := finiteUnits k C
    letI := ha.localPointedFusion
    letI := finiteUnits k L
    ∀ x, (fusionForm k L).q (ha.localReductionEquiv x) = ha.invertibleSupport_isIsotropic.reduction.q x := by
  let := finiteUnits k C
  exact ha.localUnitsReduction_q (PointedFusionCategory.mem_pointedSubcategory k A) ha.rightUnits_surjective

end CatLib.IsConnectedEtaleAlgebraObject
