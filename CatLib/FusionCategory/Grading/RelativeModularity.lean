/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:13:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
public import CatLib.FusionCategory.Grading.RelativeNeutralModularity
public import CatLib.FusionCategory.Grading.RelativeTransportComparison
public import CatLib.FusionCategory.Grading.RelativeTwist
public import CatLib.TensorCategory.Crossed.Modularity

/-!
# Spherical graded centers

For a faithful locally finite spherical grading of nonzero neutral
dimension, `SemisimpleGrading.relativeCenter_isModular` constructs the
crossed ribbon and proves modularity without a restriction on rank or
characteristic. The change-of-test isomorphisms in `Crossing.comparison`
show that the split projectors give a canonical crossing.
For globally finite rank, `FusionGrading.relativeCenter_isModular`
retains the existing bundled crossed braiding and modularity API.

The result addresses quantum-topology cc485809, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts relativeFusion relativeFintype
attribute [local instance] neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "D" => Center (γ.Component 1)
local notation "N" => γ.relativeGrading.Component 1
local notation "P" => γ.relativeGrading.component k R 1

/-- The ambient spherical pivot on the entire graded center. -/
theorem relativePivotal_spherical {p : PivotalStructure C} (hp : p.IsSpherical) :
    (γ.neutral_isTensor.relativePivotal p).IsSpherical :=
  γ.neutral_isTensor.relativePivotal_spherical p hp

variable [n : Fact γ.NeutralNonzero]

/-- Transfer the modularity criterion from the center of the neutral category. -/
theorem relativeNeutral_criterion (hf : γ.IsFaithful) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := (γ.relativeCenterCrossing hf).neutralBraided
    TensorCategory.globalDim k N ≠ 0 ∧ IsMugerNondegenerate N := by
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  let := (γ.relativeCenterCrossing hf).neutralBraided
  let := (γ.relativeCenterCrossing hf).neutralBraidedFusion
  exact RelativeCenter.nondegenerate_of_reverseCenter k (C := γ.Component 1) n.out
    (γ.relativeNeutralEquivalence hf)

/-- Nondegeneracy of the neutral crossed braiding, independent of any choice of pivot. -/
theorem relativeNeutral_nondegenerate (hf : γ.IsFaithful) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := (γ.relativeCenterCrossing hf).neutralBraided
    IsMugerNondegenerate N := by
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  exact (γ.relativeNeutral_criterion hf).2

/-- The graded center of a faithfully graded spherical fusion category is
G-modular when the neutral dimension is nonzero. The action, tensorators, duals, pivot
and crossed braiding are the canonical ones on the relative center. -/
theorem relativeCenter_isModular (hf : γ.IsFaithful)
    {p : PivotalStructure C} (hp : p.IsSpherical) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    (γ.relativeCenterCrossing hf).IsModular (γ.neutral_isTensor.relativePivotal p) := by
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  have h := γ.relativeGrading_faithful hf
  refine ⟨h, γ.relativePivotal_spherical hp, ⟨(γ.relativeCenterCrossing hf).preservesPivot _ h,
    (γ.relativeTranslation hf).twistDual p hp⟩, ?_⟩
  let := (γ.relativeCenterCrossing hf).neutralBraided
  let := (γ.relativeCenterCrossing hf).neutralBraidedFusion
  erw [RibbonStructure.isModular_iff_intrinsicDim_and_muger (C := N) k]
  exact γ.relativeNeutral_criterion hf

end CatLib.FusionGrading

namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory FusionCenter Crossing
attribute [local instance] neutralMonoidal relativeRigid relativeIsTensor
attribute [local instance] relativeNeutralMonoidal relativeNeutralRigid
attribute [local instance] relativeNeutralAbelian relativeNeutralFusion relativeNeutralBraided
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] (γ : SemisimpleGrading k C G)
    (fin : ∀ g : G, Set.Finite {i : SimpleClass C | γ.degree i = g})
    (nz : letI := (neutralTensor k γ).rigidCategory
          TensorCategory.globalDim k (component k γ 1).FullSubcategory ≠ 0)
    (hf : γ.IsFaithful)

local notation "P" => component k γ 1
local notation "t" => neutralTensor k γ
local notation "R" => RelativeCenter (ObjectProperty.ι P)
local notation "δ" => relativeGrading k γ fin nz
local notation "Q" => component k δ 1
local notation "N" => ObjectProperty.FullSubcategory Q
local notation "a" => anchor k γ hf

/-- The braiding of the neutral component is induced from the very
same crossing, compared to the identity by the action unit. -/
theorem relativeNeutral_cross (X Y : N) :
    (β_ X Y).hom.hom =
      (cross a (X := X.obj) ((relativeGrading_component k γ fin nz 1 X.obj).mp X.property)
        Y.obj).hom ≫ (oneIso a).hom.app Y.obj ▷ X.obj := by
  have hx := (relativeGrading_component k γ fin nz 1 X.obj).mp X.property
  exact RelativeCenter.Hom.ext
    ((isOver_oneIso a Y.obj X.obj.1 hx).trans (whiskerLeft_id_f_comp _ _ _)).symm

/-- The neutral ribbon twist is the crossed twist closed by the action unit. -/
theorem relativeNeutral_twist {p : PivotalStructure C} (hp : p.IsSpherical) (X : N) :
    letI := (t).relativePivotal p
    ((relativeNeutralRibbon k γ fin nz hp).θ.hom.app X).hom =
      twist a 1 X.obj ((relativeGrading_component k γ fin nz 1 X.obj).mp X.property) ≫
        (oneIso a).hom.app X.obj := by
  let q := (t).relativePivotal p
  let := q.restrict (Q).ι
  have h : (relativeNeutralRibbon k γ fin nz hp).θ.hom.app X =
      FusionCategory.rightPartialTrace X (β_ X X).hom :=
    TensorCategory.pivotalTwist_hom_app_eq_rightPartialTrace X
  rw [h, (relativeNeutralTensor k γ fin nz).rightPartialTrace_restrict q X,
    relativeNeutral_cross k γ fin nz hf, FusionCategory.rightPartialTrace_comp_right]
  rfl

/-- Turaev–Virelizier, R1449. Modularity of the canonical crossed
relative center for arbitrary groups and arbitrary characteristic.
The underlying graded category is semisimple, faithful and locally
finite. Its induced spherical pivot makes the forgetful functor pivotal,
is preserved by the action, and gives a self-dual crossed twist.
The neutral ribbon uses the restricted braiding and twist by
`relativeNeutral_cross` and `relativeNeutral_twist`.

The maps of the crossing and its coherence laws are `Crossing.cross`,
`Crossing.naturality_left`, `Crossing.naturality_right`,
`Crossing.hexagon_forward`, `Crossing.hexagon_reverse` and
`Crossing.equivariance`. -/
theorem relativeCenter_isModular {p : PivotalStructure C} (hp : p.IsSpherical) :
    letI := relativeAction k γ hf
    letI := relativeTensorAction k γ hf
    letI q := (t).relativePivotal p
    (∀ X : R, IsFiniteSemisimple X) ∧
    (δ).IsFaithful ∧
    (∀ g, Set.Finite {i : SimpleClass R | (δ).degree i = g}) ∧
    q.IsSpherical ∧
    PivotalPair.Preserves (RelativeCenter.forget (P).ι) q p ∧
    (∀ g : G, PivotalPair.Preserves (CategoricalGroupAction.act R g) q q) ∧
    (∀ (g : G) (X : R) (hX : component k γ g X.1),
      let F := CategoricalGroupAction.act R g
      (twist a g⁻¹ (F.obj (Xᘁ : R)) (dual_degree a g X hX) ≫
        (CategoricalGroupAction.cancelIsoOfMul R (inv_mul_cancel g)).hom.app (Xᘁ : R)) ▷ X ≫
        ε_ X (Xᘁ : R) =
      F.obj (Xᘁ : R) ◁ twist a g X hX ≫ Functor.LaxMonoidal.μ F (Xᘁ : R) X ≫
        F.map (ε_ X (Xᘁ : R)) ≫ Functor.OplaxMonoidal.η F) ∧
    (relativeNeutralRibbon k γ fin nz hp).IsModular k := by
  let := relativeAction k γ hf
  let := relativeTensorAction k γ hf
  let := (t).relativePivotal p
  have hq := (t).relativePivotal_spherical p hp
  refine ⟨relativeCenter_semisimple k γ fin nz, relativeGrading_faithful k γ fin nz hf,
    relativeGrading_finite k γ fin nz, hq, (t).relativePivotal_forget p,
    relativeAction_preservesPivot k γ hf fin nz _,
    ?_, relativeNeutral_isModular k γ fin nz hp⟩
  intro g X hx
  erw [← invComp_eq a g (Xᘁ : R)]
  exact twist_dual a fin nz hq g X hx (dual_degree a g X hx)

end CatLib.SemisimpleGrading
