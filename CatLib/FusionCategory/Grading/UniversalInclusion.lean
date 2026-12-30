/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:14:59 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftKernel
public import CatLib.FusionCategory.Grading.DegreeProjector
public import CatLib.FusionCategory.Grading.Pullback
public import CatLib.FusionCategory.ClosedSimpleClasses

/-! # Universal grading groups under inclusion of fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
attribute [local instance] fusionCategory
local notation "U" => fusionUniversalGradingGroup k C
local notation "d" => fusionUniversalGrading k C

variable [Fintype (SimpleClass S.Category)]
local notation "V" => fusionUniversalGradingGroup k S.Category
local notation "e" => fusionUniversalGrading k S.Category

/-- Restrict a grading along the inclusion of a full fusion subcategory. -/
def restrictGrading {G : Type*} [Group G] (γ : FusionGrading k C G) :
    FusionGrading k S.Category G :=
  γ.pullback S.property.ι (fun i => (S.simpleEquiv i).1) (fun i => (S.underlyingRepIso i).symm)

/-- The restricted grading records the ambient degree of every object. -/
theorem restrictGrading_component {G : Type*} [Group G] (γ : FusionGrading k C G)
    (g : G) (X : S.Category) :
    (S.restrictGrading γ).component k S.Category g X ↔ γ.component k C g X.obj :=
  γ.component_iff_map (S.restrictGrading γ) S.property.ι
    (fun i => (γ.component k C _).prop_of_iso (S.underlyingRepIso i)
      ((γ.component_simple_rep _ (S.simpleEquiv i).1).mpr rfl)) g X

def universalInclusion : V →* U := (S.restrictGrading (d)).lift _

theorem universalInclusion_degree (i : SimpleClass S.Category) :
    S.universalInclusion ((e).degree i) = (d).degree (S.simpleEquiv i).1 :=
  (S.restrictGrading (d)).lift_degree _ i

theorem universalInclusion_component (g : V) (X : S.Category)
    (h : (e).component k S.Category g X) :
    (d).component k C (S.universalInclusion g) X.obj :=
  (S.restrictGrading_component (d) _ X).mp
    ((S.restrictGrading (d)).component_lift g X h)

/-- Gelaki–Naidu, Lemma 6.1. The map is injective precisely when
the adjoint subcategory restricts to the intrinsic adjoint. -/
theorem universalInclusion_injective_iff :
    Function.Injective S.universalInclusion ↔
      ∀ X : S.Category, adjointSubcategory ⊤ X.obj ↔ adjointSubcategory ⊤ X := by
  rw [← fusionUniversalGrading_neutral k C, universalInclusion, FusionGrading.lift_injective_iff,
    funext_iff]
  simp only [eq_iff_iff,restrictGrading_component]

end CatLib.ClosedSimpleClasses
