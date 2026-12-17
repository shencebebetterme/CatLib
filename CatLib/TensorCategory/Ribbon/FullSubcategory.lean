/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:30:47 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Restricting ribbon structures to full monoidal subcategories

A full monoidal subcategory closed under both duals inherits the ambient
cups, caps and twist. Its inclusion preserves ribbon traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FullRibbonSubcategory
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal]

/-- Restrict the chosen cup and cap on `X.obj` and `Y.obj` without
changing the underlying maps. -/
@[instance_reducible] def pairing {X Y : P.FullSubcategory} (p : ExactPairing X.obj Y.obj) :
    ExactPairing X Y where
  coevaluation' := ObjectProperty.homMk p.coevaluation'
  evaluation' := ObjectProperty.homMk p.evaluation'
  coevaluation_evaluation' := P.ι.map_injective p.coevaluation_evaluation'
  evaluation_coevaluation' := P.ι.map_injective p.evaluation_coevaluation'

variable [RigidCategory C]
  (hd : ∀ {X : C}, P X → P (ᘁX) ∧ P Xᘁ)

/-- Dual closure gives the rigid structure with `(Xᘁ).obj = X.objᘁ` and
`(ᘁX).obj = ᘁX.obj`. -/
@[instance_reducible] def rigid : RigidCategory P.FullSubcategory where
  rightDual X := {
    rightDual := ⟨X.objᘁ, (hd X.property).2⟩
    exact := pairing P (RightRigidCategory.rightDual X.obj).exact }
  leftDual X := {
    leftDual := ⟨ᘁX.obj, (hd X.property).1⟩
    exact := pairing P (LeftRigidCategory.leftDual X.obj).exact }

variable [BraidedCategory C] (r : RibbonStructure C)

/-- The twist on the subcategory is the ambient one, `(θ X).hom = θ X.obj`. -/
def ribbon : letI := rigid P hd; RibbonStructure P.FullSubcategory := by
  letI := rigid P hd
  exact {
    θ := NatIso.ofComponents (fun X => P.isoMk (r.θ.app X.obj)) (by
      intro X Y f
      exact P.ι.map_injective (r.θ.hom.naturality f.hom))
    tensor := fun X Y => P.ι.map_injective (r.tensor X.obj Y.obj)
    ribbon := fun X => P.ι.map_injective (r.ribbon X.obj) }

/-- Restriction preserves the ambient trace of every endomorphism. -/
theorem trace {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := rigid P hd
    ((ribbon P hd r).trace f).asHom.hom = (r.trace f.hom).asHom := rfl

end CatLib.FullRibbonSubcategory
