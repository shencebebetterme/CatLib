/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:13:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
public import CatLib.FusionCategory.Grading.RelativeNeutralEquivalence
public import CatLib.FusionCategory.Grading.RelativeTwist
public import CatLib.TensorCategory.Crossed.Modularity

/-!
# Spherical graded centers

For a faithful grading in characteristic zero the relative center inherits
the ambient spherical pivot. The crossed twist is self-dual, and the
neutral component is modular for the induced braiding and ribbon.

The result addresses quantum-topology 4934c65, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts relativeFusion relativeFintype
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000

variable {k G C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "D" => Center (γ.Component 1)
local notation "N" => γ.relativeGrading.Component 1
local notation "P" => γ.relativeGrading.component k R 1

/-- The ambient spherical pivot on the entire graded center. -/
theorem relativePivotal_spherical {p : PivotalStructure C} (hp : p.IsSpherical) :
    (RelativeCenter.pivotal γ.relativeRetracts p).IsSpherical :=
  RelativeCenter.pivotal_spherical γ.relativeRetracts p hp

/-- Nondegeneracy of the neutral crossed braiding, independent of any choice of pivot. -/
theorem relativeNeutral_nondegenerate (hf : γ.IsFaithful) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := (γ.relativeCenterCrossing hf).neutralBraided
    IsMugerNondegenerate N := by
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  let := (γ.relativeCenterCrossing hf).neutralBraided
  have h := nondegenerate_reverse (isMugerNondegenerate_center (C := γ.Component 1) k)
  let := reverseBraiding D
  exact IsMugerNondegenerate.of_equivalence (γ.relativeNeutralEquivalence hf).equiv.functor h

/-- The graded center of a faithfully graded spherical fusion category is
G-modular in characteristic zero. The action, tensorators, duals, pivot
and crossed braiding are the canonical ones on the relative center. -/
theorem relativeCenter_isModular (hf : γ.IsFaithful)
    {p : PivotalStructure C} (hp : p.IsSpherical) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    (γ.relativeCenterCrossing hf).IsModular (RelativeCenter.pivotal γ.relativeRetracts p) := by
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  exact ((γ.relativeCenterCrossing hf).isModular_iff _ (γ.relativeGrading_faithful hf)
    (γ.relativePivotal_spherical hp) ((γ.relativeTranslation hf).twistDual p hp)).mpr
    (γ.relativeNeutral_nondegenerate hf)

end CatLib.FusionGrading
