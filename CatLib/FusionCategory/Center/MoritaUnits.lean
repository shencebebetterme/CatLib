/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:50:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitCardinality
public import CatLib.FusionCategory.Pointed.CenterForm

/-! # Morita invariants of the kernels of inner conjugation and evaluation

A braided equivalence of centers need not preserve the kernel of either
forgetful functor. Its underlying group isomorphism still controls the two
ends of the central extension. Its isometry preserves the intrinsic test
for nondegeneracy of the evaluation pairing and the residual form.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding FusionCenter
attribute [local instance] FusionCenter.centerRigid CentralEnd.finiteTensor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
universe u v

section
variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasScalarEnd k (𝟙_ C)]

/-- If inner conjugation is faithful on invertible classes, every central
invertible is a lift of the tensor unit. -/
def FusionCenter.unitLiftsEquivOfInnerInjective (i : Function.Injective (innerHom k C)) :
    TensorIdentityAut C ≃* (Skeleton (Center C))ˣ :=
  MulEquiv.ofBijective (unitLifts C) ⟨unitLifts_injective k, fun z =>
    (unitLifts_exact C z).mp ((injective_iff_map_eq_one _).mp i _
      ((forgetUnits_exact k C _).mpr ⟨z,rfl⟩))⟩

end

namespace AreCategoricallyMoritaEquivalent
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D]
  (h : AreCategoricallyMoritaEquivalent.{u,v} k C D)
include h

/-- The two kernel orders enter the invariant as a product. -/
theorem kernel_orders :
    Nat.card (TensorIdentityAut C) * Nat.card (innerHom k C).ker =
      Nat.card (TensorIdentityAut D) * Nat.card (innerHom k D).ker := by
  obtain ⟨e⟩ := h.centralUnits
  rw [← card_central_units_kernel k C,← card_central_units_kernel k D]
  exact Nat.card_congr e.toEquiv

theorem trivial_kernels_iff :
    (Subsingleton (TensorIdentityAut C) ∧ Function.Injective (innerHom k C)) ↔
    (Subsingleton (TensorIdentityAut D) ∧ Function.Injective (innerHom k D)) := by
  obtain ⟨e⟩ := h.centralUnits
  rw [← subsingleton_central_units_iff k C,← subsingleton_central_units_iff k D]
  exact e.toEquiv.subsingleton_congr

/-- Trivial tensor automorphisms on both sides identify the inner kernels. -/
theorem inner_kernels [Subsingleton (TensorIdentityAut C)] [Subsingleton (TensorIdentityAut D)] :
    Nonempty ((innerHom k C).ker ≃* (innerHom k D).ker) := by
  obtain ⟨e⟩ := h.centralUnits
  exact ⟨(centralUnitsEquivInnerKernel k C).symm.trans
    (e.trans (centralUnitsEquivInnerKernel k D))⟩

/-- Dually, faithfulness of conjugation on both sides identifies the
tensor automorphism groups. -/
theorem identity_auts (i : Function.Injective (innerHom k C))
    (j : Function.Injective (innerHom k D)) :
    Nonempty (TensorIdentityAut C ≃* TensorIdentityAut D) := by
  obtain ⟨e⟩ := h.centralUnits
  exact ⟨(unitLiftsEquivOfInnerInjective k C i).trans
    (e.trans (unitLiftsEquivOfInnerInjective k D j).symm)⟩

/-- The two intrinsic tests for a metric group of central invertibles
are equivalent under Morita equivalence over any field. -/
theorem inner_pairing_iff :
    letI := finiteUnits k (Center C)
    letI := finiteUnits k (Center D)
    letI := innerKernelCommGroup k C
    letI := innerKernelCommGroup k D
    letI := finite_innerKernel k C
    letI := finite_innerKernel k D
    (Function.Injective (unitRestriction k C) ∧
      (fixedInnerForm (hasScalarEnd_unit k (C := Center C))).IsMetric) ↔
    (Function.Injective (unitRestriction k D) ∧
      (fixedInnerForm (hasScalarEnd_unit k (C := Center D))).IsMetric) := by
  let := finiteUnits k (Center C)
  let := finiteUnits k (Center D)
  let := innerKernelCommGroup k C
  let := innerKernelCommGroup k D
  let := finite_innerKernel k C
  let := finite_innerKernel k D
  rw [← central_metric_iff,← central_metric_iff]
  exact h.equivalentCentersOfFiniteTensor.central_metric_iff

/-- If the central group is metric and the lifted units have the same
order, self-orthogonality of the lifted units transfers as well. -/
theorem perp_forget_iff
    (nd : letI := finiteUnits k (Center C); (fusionForm k (Center C)).IsMetric)
    (eq : Nat.card (TensorIdentityAut C) = Nat.card (TensorIdentityAut D)) :
    letI := finiteUnits k (Center C)
    letI := finiteUnits k (Center D)
    ((fusionForm k (Center C)).perp (forgetUnits C).ker = (forgetUnits C).ker) ↔
      ((fusionForm k (Center D)).perp (forgetUnits D).ker = (forgetUnits D).ker) := by
  let := finiteUnits k (Center C)
  let := finiteUnits k (Center D)
  obtain ⟨e⟩ := h.centralUnits
  have nd' := h.equivalentCentersOfFiniteTensor.central_metric_iff.mp nd
  exact (perp_ker_forgetUnits_iff_card (hasScalarEnd_unit k (C := Center C)) nd).trans
    (by rw [eq,Nat.card_congr e.toEquiv]
        exact (perp_ker_forgetUnits_iff_card (hasScalarEnd_unit k (C := Center D)) nd').symm)

end AreCategoricallyMoritaEquivalent
end CatLib
