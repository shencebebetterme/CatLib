/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:44:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeFiniteComponents
public import CatLib.FusionCategory.Grading.RelativeNeutralEquivalence
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.NondegenerateEquivalence
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.Modular.SplitCriterion

/-!
# Modularity of the neutral component in arbitrary characteristic

The center of the neutral component has nonzero dimension by the
square formula. Its reversed braiding is nondegenerate, so the ribbon
of the inherited spherical pivot has invertible S-matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Transfer both parts of the modularity criterion from the reverse center
of a fusion category of nonzero dimension. -/
theorem RelativeCenter.nondegenerate_of_reverseCenter (k : Type*) [Field k] [IsAlgClosed k]
    {C N : Type*} [Category* C] [FusionCategory k C] [Category* N]
    [BraidedFusionCategory k N] (nz : TensorCategory.globalDim k C ≠ 0)
    (e : letI := reverseBraiding (Center C); LinearBraidedEquivalence k (Center C) N) :
    TensorCategory.globalDim k N ≠ 0 ∧ IsMugerNondegenerate N := by
  let := centerRigid (C := C)
  let := fusionCategory_center_of_intrinsicDim_ne_zero k C nz
  let := FusionCategory.ofExisting k (Center C)
  have nd := nondegenerate_reverse (isMugerNondegenerate_center_of_fusion (C := C) k)
  let := reverseBraiding (Center C)
  refine ⟨?_, IsMugerNondegenerate.of_equivalence e.equiv.functor nd⟩
  rw [← FusionCategory.intrinsicDim_equivalence (k := k) e.equiv,
    FusionCategory.intrinsicDim_center_of_isFusion]
  exact pow_ne_zero _ nz

namespace SemisimpleGrading
attribute [local instance] neutralMonoidal relativeRigid relativeIsTensor

variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] (γ : SemisimpleGrading k C G)
    (fin : ∀ g : G, Set.Finite {i : SimpleClass C | γ.degree i = g})
    (nz : letI := (neutralTensor k γ).rigidCategory
          TensorCategory.globalDim k (component k γ 1).FullSubcategory ≠ 0)

local notation "P" => component k γ 1
local notation "t" => neutralTensor k γ
local notation "R" => RelativeCenter (ObjectProperty.ι P)
local notation "δ" => relativeGrading k γ fin nz
local notation "Q" => component k δ 1
local notation "N" => ObjectProperty.FullSubcategory Q
local notation "sr" => relativeCenter_semisimple k γ fin nz

include fin nz in
theorem relativeSemisimple : SemisimpleMultitensorCategory k R :=
  { semisimple := sr }


theorem relativeNeutralTensor : IsTensorSubcategory Q := by
  let := relativeTensor k γ
  let := relativeSemisimple k γ fin nz
  exact neutralTensor k δ

local notation "u" => relativeNeutralTensor k γ fin nz

theorem relativeNeutralMonoidal : (Q).IsMonoidal := (u).isMonoidal

attribute [local instance] relativeNeutralMonoidal

theorem relativeNeutralFinite : Set.Finite {i : SimpleClass R | Q i.rep} := by
  let := relativeTensor k γ
  let := relativeSemisimple k γ fin nz
  exact finite_neutral k δ (relativeGrading_finite k γ fin nz)

local instance relativeNeutralRigid : RigidCategory N := (u).rigidCategory

local instance relativeNeutralAbelian : Abelian N := (u).abelian

/-- The neutral piece is fusion even when the whole graded center has infinite rank. -/
@[instance_reducible] def relativeNeutralFusion : FusionCategory k N :=
  (u).fusionOfFiniteSupport sr k (relativeNeutralFinite k γ fin nz)

attribute [local instance] relativeNeutralFusion

/-- The inverse half-braiding on the actual neutral piece of the graded center. -/
@[instance_reducible] def relativeNeutralBraided : BraidedCategory N :=
  RelativeCenter.supportedBraided P Q (relativeGrading_component k γ fin nz 1)

attribute [local instance] relativeNeutralBraided

variable {p : PivotalStructure C} (hp : p.IsSpherical)

/-- The canonical ribbon on the neutral piece, with the pivot induced from C. -/
def relativeNeutralRibbon :
    RibbonStructure N := by
  exact ribbonOfSphericalPivot k _ (((t).relativePivotal_spherical p hp).restrict (Q).ι)

/-- The supported inclusion identifies the neutral piece with the reversed
center of the neutral category. -/
def relativeNeutralEquivalence :
    letI := reverseBraiding (Center (P).FullSubcategory)
    LinearBraidedEquivalence k (Center (P).FullSubcategory) N := by
  letI := reverseBraiding (Center (P).FullSubcategory)
  let e := relativeGrading_component k γ fin nz 1
  exact {
    equiv := (RelativeCenter.supportedInclusion P Q e).asEquivalence
    braided := RelativeCenter.supportedInclusion_braided P Q e
    additive := ⟨rfl⟩
    linear := ⟨fun _ _ => rfl⟩ }

/-- Nonzero intrinsic dimension of the neutral component suffices for
modularity of the neutral ribbon of the graded center. -/
theorem relativeNeutral_isModular :
    (relativeNeutralRibbon k γ fin nz hp).IsModular k := by
  let := (t).rigidCategory
  let := (t).abelian
  let := (t).fusionOfFiniteSupport (SemisimpleMultitensorCategory.semisimple (k := k))
    k (finite_neutral k γ fin)
  let := BraidedFusionCategory.ofExisting k N
  erw [RibbonStructure.isModular_iff_intrinsicDim_and_muger (C := N) k]
  exact RelativeCenter.nondegenerate_of_reverseCenter k nz (relativeNeutralEquivalence k γ fin nz)

end SemisimpleGrading

end CatLib
