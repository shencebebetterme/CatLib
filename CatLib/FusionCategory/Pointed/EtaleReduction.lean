/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:40:13 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.EtaleModules
public import CatLib.TensorCategory.Condensation.FreeBraiding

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
  exact (IsLocalModule A).isoMk ((T).free.mapIso (pair x.val y.val).symm ≪≫
    RightModules.freeTensoratorIso A _ _)

/-- Group homomorphism to the actual invertible classes of local modules. -/
def localInduction :
    letI := finiteUnits k C
    P →* (Skeleton L)ˣ := by
  let := finiteUnits k C
  let f : P →* Skeleton L := {
    toFun := fun x => toSkeleton (ha.localLine x)
    map_one' := by
      rw [Skeleton.one_eq]
      obtain ⟨e⟩ := (ha.mem_invertibleSupport_iff_free 1).mp ha.invertibleSupport.one_mem
      exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(IsLocalModule A).isoMk e⟩
    map_mul' := fun x y => (toSkeleton_eq_toSkeleton_iff.mpr
      ⟨ha.localLineMul x y⟩).trans (Skeleton.toSkeleton_tensorObj _ _) }
  exact f.toHomUnits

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
  ext x
  change ha.localInduction x = 1 ↔ x.val ∈ ha.invertibleSupport
  rw [Units.ext_iff, ha.localInduction_val, Units.val_one, Skeleton.one_eq,
    toSkeleton_eq_toSkeleton_iff, ha.mem_invertibleSupport_iff_free]
  exact ⟨fun ⟨e⟩ => ⟨(IsLocalModule A).ι.mapIso e⟩,
    fun ⟨e⟩ => ⟨(IsLocalModule A).isoMk e⟩⟩

/-- Surjectivity holds already for an arbitrary pre-metric form. -/
theorem localInduction_surjective :
    letI := finiteUnits k C
    Function.Surjective ha.localInduction := by
  let := finiteUnits k C
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let : Simple (𝟙_ L) := FusionCategory.simpleUnit k
  intro y
  let : Simple (rep y) := (invertible y).simple
  obtain ⟨x,⟨e⟩⟩ := ha.exists_localLine_iso (rep y)
  exact ⟨x, Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩).trans
    (toSkeleton_fromSkeleton_obj y.val))⟩

include ha in
/-- The local fusion category is pointed. -/
theorem pointed_localModules : IsPointedTensorCategory (C := L) := by
  let := finiteUnits k C
  intro Y sy
  obtain ⟨x,⟨e⟩⟩ := ha.exists_localLine_iso Y
  have inv : IsTensorInvertible (ha.localLine x) :=
    (isTensorInvertible_iff_isUnit _).mpr (ha.localInduction x).isUnit
  exact inv.of_iso e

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
  exact (QuotientGroup.quotientMulEquivOfEq ha.localInduction_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ha.localInduction ha.localInduction_surjective)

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
  let X := rep x.val
  let M := ha.localLine x
  apply (IsLocalModule A).ι.map_injective
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  change RightModules.localCrossing ((T).free.obj X) ((T).free.obj X) M.property =
    ((Q).q x.val : k) • 𝟙 ((T).free.obj X ⊗ (T).free.obj X)
  apply (cancel_epi (Functor.OplaxMonoidal.δ (T).free X X)).mp
  rw [RightModules.freeCotensorator_crossing, self_fusionForm k C x.val,
    Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

/-- The group isomorphism given by free induction is an isometry. -/
theorem localReductionEquiv_q :
    letI := finiteUnits k C
    letI := ha.localPointedFusion
    letI := finiteUnits k L
    ∀ x, (fusionForm k L).q (ha.localReductionEquiv x) = ha.invertibleSupport_isIsotropic.reduction.q x := by
  let := finiteUnits k C
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k L
  let : Simple (𝟙_ L) := FusionCategory.simpleUnit k
  intro x
  refine QuotientGroup.induction_on x ?_
  intro y
  rw [ha.localReductionEquiv_mk, PreMetricForm.IsIsotropic.reduction_mk]
  let Y := ha.localLine y
  have inv : IsTensorInvertible Y :=
    (isTensorInvertible_iff_isUnit _).mpr (ha.localInduction y).isUnit
  let : Simple (Y ⊗ Y) := (inv.tensor inv).simple
  let e : Y ≅ rep (ha.localInduction y) := (fromSkeletonToSkeletonIso Y).symm
  exact Units.ext (smul_left_injective k (id_nonzero (Y ⊗ Y))
    ((self_spec_of_iso (hasScalarEnd_unit k (C := L)) e).symm.trans (ha.localLine_braiding y)))

end CatLib.IsConnectedEtaleAlgebraObject
