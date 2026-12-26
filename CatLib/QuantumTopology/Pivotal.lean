/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:03:07 +08:00
-/
module

public import CatLib.QuantumTopology.GlobalDimension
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
    CatLib.TensorCategory.pivotalTwist C pivotalIso pivotalIso_naturality = (pivotalBraidingTwist p).θ := by
  let := p
  apply Iso.ext
  ext X
  have h : asIso (CatLib.TensorCategory.drinfeldMorphism X) = drinfeldIso X :=
    Iso.ext (drinfeldIso_hom X).symm
  change p.iso.hom.app X ≫ (asIso (CatLib.TensorCategory.drinfeldMorphism X)).inv =
    p.iso.hom.app X ≫ (drinfeldIso X).inv
  rw [h]

end Pivotal

theorem ribbon_pivotalTwist {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (r : RibbonStructure C) :
    letI := r.toBraidingTwist.toPivotal
    CatLib.TensorCategory.pivotalTwist C pivotalIso pivotalIso_naturality = r.θ := by
  let := r.toBraidingTwist.toPivotal
  rw [pivotalTwist]
  change (r.θ ≪≫ drinfeldNatIso C) ≪≫ (drinfeldNatIso C).symm = r.θ
  simp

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
    IsAdditiveSpherical.categoryDim k C = FusionCategory.intrinsicDim k C := by
  let := p
  let := additiveSpherical k p hs
  let := AdmitsFusion.ofExisting k C
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass, ← CatLib.TensorCategory.globalDim_eq_categoryDim,
    globalDim]

end Spherical
end CatLib.QuantumTopology
