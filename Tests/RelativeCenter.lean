/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:47:08 +08:00
-/
import CatLib.FusionCategory.Grading.RelativeModularity
import CatLib.FusionCategory.Grading.RelativeProjectorAction
import papers.P2009_Gelaki_Naidu_Nikshych_CentersOfGradedFusionCategories.Main

/-! # The actual center of a faithfully graded fusion category -/

open CategoryTheory MonoidalCategory CatLib
noncomputable section
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] FusionGrading.relativeFusion FusionGrading.relativeFintype

section
variable {k C G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G) (hf : γ.IsFaithful)

local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))

example : Fact γ.NeutralNonzero := inferInstance

open BimoduleFunctor
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
local notation "D" => γ.Component 1

example (g h : G) : γ.Component h ≌
    ModuleFunctor (D)ᴹᵒᵖ (γ.Component g) (γ.Component (h*g)) :=
  γ.translationEquivalence hf rfl

example (g h : G) :
    letI := postLeft (γ.Component g) (γ.centralLeftTranslation (h*g))
    letI := preRight (γ.Component (h*g)) (γ.centralLeftTranslation g)
    letI := postPre (γ.centralLeftTranslation (h*g)) (γ.centralLeftTranslation g)
    BimoduleCategoryEquivalence (Center D) (Center D) (γ.RelativePiece h)
      (BimoduleFunctor D D (γ.Component g) (γ.Component (h*g))) :=
  γ.leftTranslationBimoduleEquivalence rfl hf

example (g h : G) :
    letI := preAction (γ.Component (g*h)) (γ.centralRightTranslation g)
    letI := postAction (γ.Component g) (γ.centralRightTranslation (g*h))
    letI := prePost (γ.centralRightTranslation g) (γ.centralRightTranslation (g*h))
    BimoduleCategoryEquivalence (Center D) (Center D) (γ.RelativePiece h)
      (BimoduleFunctor D D (γ.Component g) (γ.Component (g*h))) :=
  γ.rightTranslationBimoduleEquivalence rfl hf

example :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := (γ.relativeCenterCrossing hf).neutralBraided
    letI := reverseBraiding (Center D)
    LinearBraidedEquivalence k (Center D) (γ.relativeGrading.Component 1) :=
  γ.relativeNeutralEquivalence hf

example (p : PivotalStructure C) :
    FusionCenter.PivotalPair.Preserves (RelativeCenter.forget (γ.component k C 1).ι)
      (γ.neutral_isTensor.relativePivotal p) p :=
  γ.neutral_isTensor.relativePivotal_forget p

example (p : PivotalStructure C) (hp : p.IsSpherical) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    (γ.relativeCenterCrossing hf).IsRibbon (γ.neutral_isTensor.relativePivotal p) := by
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  exact (γ.relativeCenter_isModular hf hp).ribbon

example (p : PivotalStructure C) (hp : p.IsSpherical) :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := γ.relativeGrading.neutralFusionCategory
    letI := (γ.relativeCenterCrossing hf).neutralBraided
    ((γ.relativeCenterCrossing hf).neutralRibbon (γ.neutral_isTensor.relativePivotal p)
      (γ.relativePivotal_spherical hp)).IsModular k := by
  let := γ.relativeAction hf
  let := (γ.relativeTranslation hf).tensorAction
  exact (γ.relativeCenter_isModular hf hp).neutral

include hf in
example : γ.relativeGrading.IsFaithful := γ.relativeGrading_faithful hf

example :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    CrossedBraiding γ.relativeGrading := γ.relativeCenterCrossing hf

example :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := (γ.relativeCenterCrossing hf).gauging
    letI := reverseBraiding (Center C)
    LinearBraidedEquivalence k (EquivariantObject G R) (Center C) :=
  γ.relativeCenterEquivalence hf

example :
    letI := γ.gradedCenterAction hf
    letI := γ.gradedCenterTensorAction hf
    letI := reverseBraiding (Center (γ.Component 1))
    IsBraidedGroupAction G (Center (γ.Component 1)) := γ.gradedCenterAction_braided hf

end

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type*} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]

example (γ : FusionGrading k C G) (hf : γ.IsFaithful) (Z : Center C) :
    γ.representationFunctor.essImage Z ↔
      IsSumOfTensorUnits ((RelativeCenter.restrict (γ.component k C 1).ι).obj Z) :=
  γ.representation_essImage_iff hf Z

#print axioms FusionGrading.cancel_component
#print axioms FusionGrading.existsUnique_component_map_on
#print axioms FusionGrading.componentTranslations
#print axioms FusionGrading.componentTranslationsFullyFaithful
#print axioms FusionGrading.translation_summand
#print axioms FusionGrading.translationEquivalence
#print axioms FusionGrading.RelativePiece
#print axioms FusionGrading.leftTranslations
#print axioms FusionGrading.leftTranslationsFullyFaithful
#print axioms FusionGrading.actionCoefficient
#print axioms FusionGrading.representingPiece
#print axioms FusionGrading.representingPieceIso
#print axioms FusionGrading.leftTranslationEquivalence
#print axioms FusionGrading.rightTranslations
#print axioms FusionGrading.rightTranslationEquivalence
#print axioms BimoduleFunctor.prePost
#print axioms BimoduleFunctor.postPre
#print axioms FusionGrading.centralLeftTranslation
#print axioms FusionGrading.centralRightTranslation
#print axioms FusionGrading.leftTranslationBimoduleEquivalence
#print axioms FusionGrading.rightTranslationBimoduleEquivalence
#print axioms RelativeCenter.centralLift
#print axioms RelativeCenter.fusion
#print axioms RelativeCenter.exists_restrict_retract
#print axioms FusionGrading.relativeGrading
#print axioms FusionGrading.relativeGrading_component
#print axioms FusionGrading.relativeGrading_faithful
#print axioms FusionGrading.translatedCoefficient
#print axioms FusionGrading.translatedCoefficient_comm
#print axioms FusionGrading.translatedCoefficient_mul
#print axioms FusionGrading.relativeAction
#print axioms FusionGrading.relativeTranslation
#print axioms FusionGrading.RelativeTranslation.tensorAction
#print axioms FusionGrading.RelativeTranslation.translate_relative
#print axioms FusionGrading.RelativeTranslation.pieceAction
#print axioms FusionGrading.RelativeTranslation.pieceComparisonIso
#print axioms FusionGrading.RelativeTranslation.cross
#print axioms FusionGrading.RelativeTranslation.cross_left
#print axioms FusionGrading.RelativeTranslation.cross_right
#print axioms FusionGrading.RelativeTranslation.equivariance
#print axioms FusionGrading.RelativeTranslation.forward
#print axioms FusionGrading.RelativeTranslation.reverse
#print axioms FusionGrading.RelativeTranslation.unit_left
#print axioms FusionGrading.RelativeTranslation.unit_right
#print axioms FusionGrading.relativeCenterCrossing
#print axioms RelativeCenter.ofSubcategoryFullyFaithful
#print axioms RelativeCenter.Stable.tensorAction
#print axioms FusionGrading.gradedCenterAction
#print axioms FusionGrading.gradedCenterTensorAction
#print axioms FusionGrading.gradedCenterAction_braided
#print axioms FusionGrading.RelativeTranslation.comparison
#print axioms FusionGrading.RelativeTranslation.fullyFaithful
#print axioms FusionGrading.RelativeTranslation.comparisonMonoidal
#print axioms FusionGrading.RelativeTranslation.extension_homogeneous
#print axioms FusionGrading.RelativeTranslation.extension_neutral
#print axioms FusionGrading.RelativeTranslation.centralObject
#print axioms FusionGrading.RelativeTranslation.comparisonIso
#print axioms FusionGrading.RelativeTranslation.gauged_exchange
#print axioms FusionGrading.RelativeTranslation.braidedComparison
#print axioms FusionGrading.relativeCenterEquivalence
#print axioms FusionGrading.relativeColumn
#print axioms FusionGrading.relativeCopower
#print axioms FusionGrading.translate_column
#print axioms FusionGrading.RelativeTranslation.representationComparison
#print axioms FusionGrading.representation_essImage_iff
#print axioms FusionGrading.neutralCarriers_essImage_iff_centralizes
#print axioms FusionGrading.neutralCenterEquivalence
#print axioms FusionGrading.relativeSupport_eq
#print axioms FusionGrading.relativeNeutral
#print axioms FusionGrading.relativeNeutralEquivalence
#print axioms RelativeCenter.pivotal_forget
#print axioms CrossedBraiding.twist_naturality
#print axioms CrossedBraiding.neutralRibbon_twist
#print axioms CrossedBraiding.IsModular.gauging
#print axioms FusionGrading.relativeCenter_isModular

-- The action and its monoidal structure are induced by the projectors
-- for homogeneous objects of nonzero dimension.
#print axioms FusionGrading.RelativeTranslation.transition_idempotent
#print axioms FusionGrading.RelativeTranslation.transition_limit
#print axioms FusionGrading.RelativeTranslation.monoidal_limit
#print axioms FusionGrading.RelativeTranslation.halfBraiding_eq
#print axioms FusionGrading.RelativeTranslation.map_eq
#print axioms FusionGrading.RelativeTranslation.tensorator_eq
#print axioms FusionGrading.RelativeTranslation.unit_eq
#print axioms FusionGrading.RelativeTranslation.inverseMul_eq
#print axioms FusionGrading.RelativeTranslation.actionUnit_eq
#print axioms FusionGrading.RelativeTranslation.openExchange_projection
#print axioms FusionGrading.RelativeTranslation.enhanced_cross

-- No [CharZero k], finite group or global finiteness of the ambient rank.
section
open SemisimpleGrading
attribute [local instance] neutralMonoidal relativeRigid relativeIsTensor
attribute [local instance] relativeNeutralMonoidal relativeNeutralRigid
attribute [local instance] relativeNeutralAbelian relativeNeutralFusion relativeNeutralBraided

variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] (γ : SemisimpleGrading k C G)
    (fin : ∀ g : G, Set.Finite {i : SimpleClass C | γ.degree i = g})
    (nz : letI := (neutralTensor k γ).rigidCategory
          TensorCategory.globalDim k (component k γ 1).FullSubcategory ≠ 0)

local notation "P" => component k γ 1
local notation "R" => RelativeCenter (ObjectProperty.ι P)
local notation "δ" => relativeGrading k γ fin nz

example (p : PivotalStructure C) :
    FusionCenter.PivotalPair.Preserves (RelativeCenter.forget (P).ι)
      ((neutralTensor k γ).relativePivotal p) p :=
  (neutralTensor k γ).relativePivotal_forget p

example (p : PivotalStructure C) (hp : p.IsSpherical) :
    ((neutralTensor k γ).relativePivotal p).IsSpherical :=
  (neutralTensor k γ).relativePivotal_spherical p hp

example (hf : γ.IsFaithful) : (δ).IsFaithful := relativeGrading_faithful k γ fin nz hf

example (g : G) : Set.Finite {j : SimpleClass R | (δ).degree j = g} :=
  relativeGrading_finite k γ fin nz g

example (p : PivotalStructure C) (hp : p.IsSpherical) :
    (relativeNeutralRibbon k γ fin nz hp).IsModular k :=
  relativeNeutral_isModular k γ fin nz hp

example (hf : γ.IsFaithful) (g : G) (p : PivotalStructure C) (hp : p.IsSpherical) :
    letI := relativeAction k γ hf
    letI := relativeTensorAction k γ hf
    letI q := (neutralTensor k γ).relativePivotal p
    FusionCenter.PivotalPair.Preserves (CategoricalGroupAction.act R g) q q :=
  (relativeCenter_isModular k γ fin nz hf hp).2.2.2.2.2.1 g

example (hf : γ.IsFaithful) (g : G) (X Y : R) (hx : component k γ g X.1) :
    letI := relativeAction k γ hf
    X ⊗ Y ≅ (CategoricalGroupAction.act R g).obj Y ⊗ X :=
  Crossing.cross (anchor k γ hf) (X := X) hx Y

end

#print axioms IsTensorSubcategory.relativePivotal_forget
#print axioms IsTensorSubcategory.relativePivotal_spherical
#print axioms IsTensorSubcategory.relativeCenter_semisimple
#print axioms IsTensorSubcategory.relativeCenter_induction
#print axioms SemisimpleGrading.relativeGrading_faithful
#print axioms SemisimpleGrading.relativeGrading_finite
#print axioms SemisimpleGrading.relativeNeutral_isModular
#print axioms SemisimpleGrading.Crossing.comparison_monoidal
#print axioms SemisimpleGrading.Crossing.comparison_mul
#print axioms SemisimpleGrading.Crossing.comparison_cross
#print axioms SemisimpleGrading.Crossing.hexagon_forward
#print axioms SemisimpleGrading.Crossing.hexagon_reverse
#print axioms SemisimpleGrading.Crossing.equivariance
#print axioms SemisimpleGrading.relativeAction_preservesPivot
#print axioms SemisimpleGrading.Crossing.twist_dual
#print axioms SemisimpleGrading.relativeNeutral_cross
#print axioms SemisimpleGrading.relativeNeutral_twist
#print axioms SemisimpleGrading.relativeCenter_isModular

-- The full crossed theorem in arbitrary characteristic. There is no
-- hypothesis on the dimension of C or on the order of the grading group.
section
attribute [local instance] FusionGrading.neutralFusionCategory
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    (hf : γ.IsFaithful) (nz : TensorCategory.globalDim k (γ.Component 1) ≠ 0)

example (p : PivotalStructure C) (hp : p.IsSpherical) :
    letI : Fact γ.NeutralNonzero := ⟨nz⟩
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    (γ.relativeCenterCrossing hf).IsModular (γ.neutral_isTensor.relativePivotal p) := by
  let : Fact γ.NeutralNonzero := ⟨nz⟩
  exact γ.relativeCenter_isModular hf hp

example (p : PivotalStructure C) (hp : p.IsSpherical)
    {g : G} {V : C} (hv : γ.component k C g V) (hd : p.scalarDim k V ≠ 0)
    (A : RelativeCenter (γ.component k C 1).ι) :
    letI : Fact γ.NeutralNonzero := ⟨nz⟩
    letI := γ.relativeAction hf
    let s := γ.relativeTranslation hf
    s.inclusion p hv A ≫ s.projection p hv A = 𝟙 _ := by
  let : Fact γ.NeutralNonzero := ⟨nz⟩
  let := γ.relativeAction hf
  exact (γ.relativeTranslation hf).inclusion_projection p hp hv hd A

end

#print axioms FusionGrading.RelativeTranslation.reverseTwist_dual
#print axioms FusionGrading.relativeNeutral_criterion
