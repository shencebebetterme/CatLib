/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:03:07 +08:00
-/
module
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.FusionCategory.Dimension.IntrinsicBasic

public import CatLib.FusionCategory.Center.Balancing
public import CatLib.TensorCategory.Pivotal.SphericalTrace
public import CatLib.TensorCategory.Ribbon.RibbonPivotal
public import CatLib.TensorCategory.Semisimple.Spherical.Laws
public import CatLib.TensorCategory.GlobalDimSpherical.Properties
public import CatLib.TensorCategory.PivotalTwist

/-! # Twists and spherical dimensions of a chosen pivot -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionCenter
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)
set_option backward.isDefEq.respectTransparency false

section Pivotal
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

variable [BraidedCategory C]

theorem pivotalTwist (p : PivotalStructure C) :
    letI := p
    CatLib.TensorCategory.pivotalTwist C pivotalIso pivotalIso_naturality = (pivotalBraidingTwist p).θ := rfl

end Pivotal

theorem ribbon_pivotalTwist {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (r : RibbonStructure C) :
    letI := r.toBraidingTwist.toPivotal
    CatLib.TensorCategory.pivotalTwist C pivotalIso pivotalIso_naturality = r.θ :=
  congrArg BraidingTwist.θ (pivotalBraidingTwist_toPivotal r.toBraidingTwist)

section Spherical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

theorem additiveSpherical :
    letI := p
    IsAdditiveSpherical k C := by
  let := p
  exact { (⟨p.isTraceSpherical_of_isSpherical k hs⟩ : TraceSpherical C) with
    algebraMap_bijective := IsFusionCategory.unit_scalars (k := k)
    finite_hom := LocallyFinite.hom_finite (k := k) }

theorem sphericalDim :
    letI := p
    letI := additiveSpherical k p hs
    IsAdditiveSpherical.categoryDim k C = TensorCategory.globalDim k C := by
  let := p
  let := additiveSpherical k p hs
  let := AdmitsFusion.ofExisting k C
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass, ← CatLib.TensorCategory.globalDim_eq_categoryDim]

end Spherical
end CatLib.QuantumTopology
