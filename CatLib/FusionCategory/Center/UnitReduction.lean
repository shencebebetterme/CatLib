/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:16:35 +08:00
-/
module

public import CatLib.FusionCategory.Center.CentralUnitKernel
public import CatLib.FusionCategory.Center.UnitPairing
public import CatLib.GroupTheory.PreMetricReduction

/-! # Reduction of the quadratic form on central invertibles

For a tensor automorphism of the identity, restrict its character to the
kernel of conjugation, precisely the invertible classes which admit a
central lift. The two kernels of this pairing describe the intersection
of the radical with the unit lifts and the group underlying the isotropic
reduction. This tests nondegeneracy without assuming a split extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory PointedBraiding TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasScalarEnd k (𝟙_ C)]

/-- The pairing between tensor automorphisms and the kernel of conjugation. -/
def unitRestriction : TensorIdentityAut C →* ((innerHom k C).ker →* kˣ) :=
  (MonoidHom.domRestrictHom _ kˣ).comp (restrictUnits k)

@[simp] theorem unitRestriction_apply (s : TensorIdentityAut C) (x : (innerHom k C).ker) :
    unitRestriction k C s x = restrictUnits k s x.val := rfl

/-- The kernel of conjugation is commutative even if the group of all
invertibles is nonabelian. -/
@[instance_reducible] def innerKernelCommGroup : CommGroup (innerHom k C).ker :=
  (forgetToInnerKernel k C).commGroupOfSurjective (forgetToInnerKernel_surjective k C)

variable {k C} [Finite (Skeleton (Center C))ˣ] (h : HasScalarEnd k (𝟙_ (Center C)))
local notation "K" => MonoidHom.ker (forgetUnits C)
local notation "q" => preMetricForm h
local notation "b" => unitRestriction k C

omit [HasScalarEnd k (𝟙_ C)] in
theorem isotropic_ker_forgetUnits : (q).IsIsotropic (K) :=
  fun x hx => self_ker_forgetUnits h x hx

/-- The left kernel consists of lifts which exchange trivially with every
central invertible. -/
theorem unitLifts_radical_iff (s : TensorIdentityAut C) :
    unitLifts C s ∈ (q).radical ↔ s ∈ (b).ker := by
  rw [unitLifts_mem_radical_iff, ← innerHom_ker k C]
  exact MonoidHom.domRestrict_eq_one_iff.symm

theorem disjoint_radical_iff :
    Disjoint (q).radical (K) ↔ Function.Injective (b) := by
  rw [Subgroup.disjoint_def,injective_iff_map_eq_one]
  constructor
  · intro d s hs
    apply unitLifts_injective k
    rw [map_one]
    exact d ((unitLifts_radical_iff h s).mpr hs) (forgetUnits_unitLifts s)
  · intro inj u hu hk
    obtain ⟨s,rfl⟩ := (unitLifts_exact C u).mp hk
    rw [inj s ((unitLifts_radical_iff h s).mp hu),map_one]

/-- The right kernel consists of the underlying classes of objects
orthogonal to every lift of the unit. -/
theorem mem_perp_kernel_iff (u : (Skeleton (Center C))ˣ) :
    u ∈ (q).perp (K) ↔ forgetToInnerKernel k C u ∈ (b).flip.ker := by
  rw [PreMetricForm.mem_perp]
  have e (s : TensorIdentityAut C) :
      polarization (q).q u (unitLifts C s) = (b).flip (forgetToInnerKernel k C u) s :=
    (Units.ext ((q).pointedS_comm _ _)).trans (polarization_unitLifts h s u)
  constructor
  · intro he
    exact MonoidHom.ext fun s => (e s).symm.trans (he _ (forgetUnits_unitLifts s))
  · intro a v hv
    obtain ⟨s,rfl⟩ := (unitLifts_exact C v).mp hv
    exact (e s).trans (DFunLike.congr_fun (show (b).flip _ = 1 from a) s)

/-- Forgetting the crossing onto the right kernel. -/
def forgetPerp : (q).perp (K) →* (b).flip.ker :=
  ((forgetToInnerKernel k C).comp ((q).perp (K)).subtype).codRestrict _
    (fun x => (mem_perp_kernel_iff h x).mp x.property)

theorem forgetPerp_surjective : Function.Surjective (forgetPerp h) := by
  rintro ⟨x,hx⟩
  obtain ⟨u,rfl⟩ := forgetToInnerKernel_surjective k C x
  exact ⟨⟨u,(mem_perp_kernel_iff h u).mpr hx⟩,rfl⟩

theorem forgetPerp_ker : (forgetPerp h).ker = (K).subgroupOf ((q).perp (K)) := by
  ext x
  rw [MonoidHom.mem_ker,Subtype.ext_iff,Subtype.ext_iff]
  rfl

/-- The reduction records exactly the classes on which every tensor
automorphism acts as the identity. -/
def reductionEquiv :
    (q).Reduction (K) ≃* (b).flip.ker :=
  (QuotientGroup.quotientMulEquivOfEq (forgetPerp_ker h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (forgetPerp_surjective h))

@[simp] theorem reductionEquiv_apply (u : (q).perp (K)) :
    reductionEquiv h (QuotientGroup.mk u) = forgetPerp h u := rfl

theorem central_metric_iff_reduction :
    (q).IsMetric ↔ Function.Injective (b) ∧ (isotropic_ker_forgetUnits h).reduction.IsMetric := by
  rw [(isotropic_ker_forgetUnits h).isMetric_iff,disjoint_radical_iff,and_comm]

variable (k C)
omit [HasScalarEnd k (𝟙_ C)] in
theorem finite_innerKernel : Finite (innerHom k C).ker :=
  Finite.of_surjective (forgetToInnerKernel k C) (forgetToInnerKernel_surjective k C)

variable {k C}

/-- The quadratic form on the part of the inner kernel fixed by every
tensor automorphism of the identity. -/
def fixedInnerForm :
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    PreMetricForm k (b).flip.ker :=
  letI := innerKernelCommGroup k C
  letI := finite_innerKernel k C
  (isotropic_ker_forgetUnits h).reduction.reindex (reductionEquiv h).symm

/-- Any central lift of a fixed class computes the descended form. -/
theorem fixedInnerForm_apply (u : (q).perp (K)) :
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    (fixedInnerForm h).q (forgetPerp h u) = self h u.val := by
  let := innerKernelCommGroup k C
  let := finite_innerKernel k C
  change (isotropic_ker_forgetUnits h).reduction.q
      ((reductionEquiv h).symm (forgetPerp h u)) = _
  rw [← reductionEquiv_apply,MulEquiv.symm_apply_apply]
  rfl

/-- An intrinsic test on the base category for the metric property of
the central invertibles. -/
theorem central_metric_iff :
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    (q).IsMetric ↔ Function.Injective (b) ∧ (fixedInnerForm h).IsMetric := by
  let := innerKernelCommGroup k C
  let := finite_innerKernel k C
  rw [central_metric_iff_reduction,fixedInnerForm,PreMetricForm.isMetric_reindex_iff]

end CatLib.FusionCenter
