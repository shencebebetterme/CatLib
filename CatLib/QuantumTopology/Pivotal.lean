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
public import Canon.Lemmas.TensorCat.SemisimpleSpherical
public import Canon.Lemmas.TensorCat.GlobalDimSpherical.Additional
public import Canon.TensorCat.PivotalTwist

/-! # Pivots and the two conventions for closing a trace

The tensor comparisons for the double dual are inverse to one another.
Quantum-topology names a trace by the side of the closure. CatLib uses
the EGNO convention, exchanging the two names.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionCenter
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
set_option backward.isDefEq.respectTransparency false

section Pivotal
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The identity on components, with the monoidality equation read in
the opposite direction. -/
@[instance_reducible] def pivotal (p : PivotalStructure C) : PivotalCategoryB C where
  pivotalIso := p.iso.app
  pivotalIso_naturality f := p.iso.hom.naturality f
  pivotalIso_tensor X Y := by
    change p.iso.hom.app (X ⊗ Y) ≫ (doubleDualTensor X Y).inv = _
    rw [p.tensor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl

def ofPivotal (p : PivotalCategoryB C) : PivotalStructure C where
  iso := NatIso.ofComponents p.pivotalIso (fun f => p.pivotalIso_naturality f)
  tensor X Y := by
    apply (cancel_mono (doubleDualTensor X Y).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact p.pivotalIso_tensor X Y

def pivotalEquiv : PivotalStructure C ≃ PivotalCategoryB C where
  toFun := pivotal
  invFun := ofPivotal
  left_inv _ := rfl
  right_inv _ := rfl

theorem rightTrace (p : PivotalStructure C) {X : C} (f : X ⟶ X) :
    letI := pivotal p
    PivotalCategoryB.rightTrace f = p.leftTrace f := rfl

theorem leftTrace (p : PivotalStructure C) {X : C} (f : X ⟶ X) :
    letI := pivotal p
    PivotalCategoryB.leftTrace f = p.rightTrace f := by
  change η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (p.iso.inv.app X ≫ f) ≫ ε_ X (Xᘁ : C) =
    (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ p.iso.inv.app X) ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)
  rw [whiskerLeft_comp, Category.assoc, Category.assoc]

theorem spherical_iff (p : PivotalStructure C) :
    letI := pivotal p
    CategoryTheory.IsSpherical C ↔ p.IsTraceSpherical := by
  let := pivotal p
  constructor
  · intro h X f
    rw [← rightTrace, ← leftTrace]
    exact (h.leftTrace_eq_rightTrace f).symm
  · intro h
    exact ⟨fun f => (leftTrace p f).trans ((h f).symm.trans (rightTrace p f).symm)⟩

variable [BraidedCategory C]

theorem pivotalTwist (p : PivotalStructure C) :
    letI := pivotal p
    TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality = (pivotalBraidingTwist p).θ := by
  let := pivotal p
  apply Iso.ext
  ext X
  have h : asIso (TensorCat.drinfeldMorphism X) = drinfeldIso X :=
    Iso.ext (drinfeldIso_hom X).symm
  change p.iso.hom.app X ≫ (asIso (TensorCat.drinfeldMorphism X)).inv =
    p.iso.hom.app X ≫ (drinfeldIso X).inv
  rw [h]

end Pivotal

theorem ribbon_pivotalTwist {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (r : RibbonStructure C) :
    letI := pivotal r.toBraidingTwist.toPivotal
    TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality = r.θ := by
  let := pivotal r.toBraidingTwist.toPivotal
  rw [pivotalTwist]
  change (r.θ ≪≫ drinfeldNatIso C) ≪≫ (drinfeldNatIso C).symm = r.θ
  simp

section Spherical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

theorem additiveSpherical :
    letI := pivotal p
    IsAdditiveSpherical k C := by
  let := pivotal p
  exact { (spherical_iff p).mpr (p.isTraceSpherical_of_isSpherical k hs) with
    algebraMap_bijective := IsFusionCategory.unit_scalars (k := k)
    finite_hom := LocallyFinite.hom_finite (k := k) }

theorem sphericalDim :
    letI := pivotal p
    letI := additiveSpherical k p hs
    IsAdditiveSpherical.categoryDim k C = FusionCategory.intrinsicDim k C := by
  let := pivotal p
  let := additiveSpherical k p hs
  let := isFusion k C
  rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass, ← TensorCat.globalDim_eq_categoryDim,
    globalDim]

end Spherical
end CatLib.QuantumTopology
