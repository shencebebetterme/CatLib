/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:14:59 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSeries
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
    FusionGrading k S.Category G where
  degree i := γ.degree (S.simpleEquiv i).1
  mul_degree i j l h := by
    apply γ.mul_degree
    change (fusionClassBasis k).repr (fusionClassBasis k _ * fusionClassBasis k _) _ ≠ 0
    change (fusionClassBasis k).repr (fusionClassBasis k i * fusionClassBasis k j) l ≠ 0 at h
    rw [fusionClassBasis_mul_coeff,S.multiplicity] at h
    rw [fusionClassBasis_mul_coeff]
    exact h

def universalInclusion : V →* U := (S.restrictGrading (d)).lift _

theorem universalInclusion_degree (i : SimpleClass S.Category) :
    S.universalInclusion ((e).degree i) = (d).degree (S.simpleEquiv i).1 :=
  (S.restrictGrading (d)).lift_degree _ i

theorem universalInclusion_component (g : V) (X : S.Category)
    (h : (e).component k S.Category g X) :
    (d).component k C (S.universalInclusion g) X.obj := by
  rintro j ⟨f,nz⟩
  obtain ⟨i,hi⟩ := S.simpleEquiv.surjective ⟨j,X.property j ⟨f,nz⟩⟩
  have a : (S.simpleEquiv i).1 = j := congrArg Subtype.val hi
  subst j
  let b := S.underlyingRepIso i
  have t : (e).degree i = g := h i ⟨S.property.homMk (b.inv ≫ f),by
    intro z
    have eq : b.inv ≫ f = 0 := congrArg (fun u : i.rep ⟶ X => u.hom) z
    exact nz ((cancel_epi b.inv).mp (by rw [eq,comp_zero]))⟩
  rw [← t,universalInclusion_degree]

/-- Gelaki–Naidu, Lemma 6.1. The map is injective precisely when
the adjoint subcategory restricts to the intrinsic adjoint. -/
theorem universalInclusion_injective_iff :
    Function.Injective S.universalInclusion ↔
      ∀ X : S.Category, adjointSubcategory ⊤ X.obj ↔ adjointSubcategory ⊤ X := by
  rw [← fusionUniversalGrading_neutral k C,← fusionUniversalGrading_neutral k S.Category]
  constructor
  · intro inj X
    constructor
    · intro h i hi
      obtain ⟨f,nz⟩ := hi
      apply inj
      rw [universalInclusion_degree,map_one]
      let b := S.underlyingRepIso i
      apply h
      refine ⟨b.hom ≫ f.hom,fun z => nz (ObjectProperty.hom_ext _ ?_)⟩
      change f.hom = 0
      rw [← cancel_epi b.hom,z,comp_zero]
    · intro h
      simpa only [map_one] using S.universalInclusion_component 1 X h
  · intro h
    apply (injective_iff_map_eq_one _).mpr
    intro g hg
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k S.Category g
    have t := S.universalInclusion_component _ i.rep
      (((e).component_simple_rep _ i).mpr rfl)
    rw [hg] at t
    exact ((e).component_simple_rep 1 i).mp ((h _).mp t)

end CatLib.ClosedSimpleClasses
