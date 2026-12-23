/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:34:49 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Cocommutative

/-! # The Hopf projection of the double onto its cocommutative factor -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)
attribute [local instance] dualCopHopfAlgebra

/-- The actual dual inclusion into the presented double. -/
def dualInclusion : D →ₐc[k] Presented k H :=
  (projection k H).comp (OrderedPresentation.inrBialgHom k H (D))

theorem dualInclusion_right (φ : D) :
    dualInclusion k H φ = OrderedPresentation.right (cross k H) φ :=
  projection_apply k H _

theorem dualInclusion_injective : Function.Injective (dualInclusion k H) := by
  intro x y e
  apply ofDual_injective k H
  rw [← presentationEquiv_right,← presentationEquiv_right,
    ← dualInclusion_right,← dualInclusion_right,e]

variable [IsCocomm k H]

def dropDual : Presented k H →ₐ[k] H :=
  OrderedPresentation.lift (cross k H) (AlgHom.id k H) (dualScalar k H) (cross_counit k H)

def dropFree : OrderedPresentation.free k H (D) →ₐc[k] H :=
  OrderedPresentation.freeLiftBialgHom (BialgHom.id k H)
    ((Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k (D)))

theorem drop_projection (x : OrderedPresentation.free k H (D)) :
    dropDual k H (projection k H x) = dropFree k H x := by
  rw [projection_apply]
  rfl

omit [IsCocomm k H] in
theorem projection_onto : Function.Surjective (projection k H) := by
  intro x
  obtain ⟨w,h⟩ := OrderedPresentation.proj_surjective (cross k H) x
  exact ⟨w,(projection_apply k H w).trans h⟩

/-- The map ε ⊗ id is multiplicative by the cross relation. Its coalgebra
laws descend from the free Hopf product. -/
def retraction : Presented k H →ₐc[k] H := by
  let p := projection k H
  let d := dropDual k H
  refine BialgHom.ofAlgHom d (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · obtain ⟨w,rfl⟩ := projection_onto k H a
    change counit (R:=k) (dropDual k H (projection k H w)) = counit (R:=k) (p w)
    rw [drop_projection,CoalgHomClass.counit_comp_apply,CoalgHomClass.counit_comp_apply]
  · obtain ⟨w,rfl⟩ := projection_onto k H a
    have e : d.toLinearMap ∘ₗ p.toLinearMap = (dropFree k H).toLinearMap :=
      LinearMap.ext (drop_projection k H)
    change TensorProduct.map d.toLinearMap d.toLinearMap (comul (R:=k) (p w)) =
      comul (R:=k) (dropDual k H (projection k H w))
    rw [drop_projection,← CoalgHomClass.map_comp_comul_apply p,TensorProduct.map_map]
    change TensorProduct.map (d.toLinearMap ∘ₗ p.toLinearMap)
      (d.toLinearMap ∘ₗ p.toLinearMap) _ = _
    rw [e]
    exact CoalgHomClass.map_comp_comul_apply (dropFree k H) w

theorem retraction_left (a : H) :
    retraction k H (OrderedPresentation.left (cross k H) a) = a :=
  OrderedPresentation.lift_left (cross k H) (AlgHom.id k H) (dualScalar k H) (cross_counit k H) a

theorem retraction_surjective : Function.Surjective (retraction k H) :=
  fun a => ⟨_,retraction_left k H a⟩

theorem retraction_dual (φ : D) :
    retraction k H (dualInclusion k H φ) = algebraMap k H (φ.ofConv 1) := by
  rw [dualInclusion_right]
  exact OrderedPresentation.lift_right (cross k H) (AlgHom.id k H) (dualScalar k H)
    (cross_counit k H) φ

end CatLib.QuantumDouble
