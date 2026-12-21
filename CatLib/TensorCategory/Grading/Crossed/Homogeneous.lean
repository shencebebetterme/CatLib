/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:43:39 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Components
public import CatLib.CategoryTheory.Linear.TensorGenerators
public import CatLib.CategoryTheory.Abelian.Topologizing.Generators
public import CatLib.FusionCategory.Equivalence

/-! # Homogeneous tensor generators of a graded abelian category -/
@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type u} [Group G] (γ : LinearGrading k C G)
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts

structure Tagged where
  degree : G
  obj : C
  member : γ.component degree obj

abbrev Homogeneous := InducedCategory C (Tagged.obj (γ := γ))

abbrev tagComponent {g : G} (m : γ.Component g) : γ.Homogeneous := ⟨g,m.obj,m.property⟩

def homogeneousTensor (X Y : γ.Homogeneous) : γ.Homogeneous :=
  ⟨X.degree * Y.degree,X.obj ⊗ Y.obj,γ.tensor_support X.member Y.member⟩

/-- Forget the degree tag, keeping all ambient maps between homogeneous objects. -/
abbrev homogeneousInclusion : γ.Homogeneous ⥤ C := inducedFunctor (Tagged.obj (γ := γ))

instance : MonoidalCategoryStruct γ.Homogeneous where
  tensorObj := γ.homogeneousTensor
  whiskerLeft X _ _ f := InducedCategory.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ Y.obj)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨1,𝟙_ C,(γ.component 1).prop_unit⟩
  associator X Y Z := InducedCategory.isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := InducedCategory.isoMk (λ_ X.obj)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.obj)

/-- The inclusion of tagged objects preserves tensor and unit by definition. -/
def homogeneousInducing : Monoidal.InducingFunctorData γ.homogeneousInclusion where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X {_ _} f := by
    change X.obj ◁ f.hom = 𝟙 _ ≫ (X.obj ◁ f.hom) ≫ 𝟙 _
    simp
  whiskerRight_eq f Y := by
    change f.hom ▷ Y.obj = 𝟙 _ ≫ (f.hom ▷ Y.obj) ≫ 𝟙 _
    simp
  tensorHom_eq f g := by
    change (f.hom ⊗ₘ g.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    simp
  associator_eq X Y Z := by
    change (α_ X.obj Y.obj Z.obj).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 Z.obj)) ≫
      (α_ X.obj Y.obj Z.obj).hom ≫ (𝟙 X.obj ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp
  leftUnitor_eq X := by
    change (λ_ X.obj).hom = (𝟙 _ ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X.obj)) ≫ (λ_ X.obj).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.obj).hom = (𝟙 _ ≫ (𝟙 X.obj ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X.obj).hom
    simp

instance : MonoidalCategory γ.Homogeneous :=
  Monoidal.induced γ.homogeneousInclusion γ.homogeneousInducing

instance : γ.homogeneousInclusion.Monoidal :=
  Monoidal.fromInducedMonoidal γ.homogeneousInclusion γ.homogeneousInducing

instance : γ.homogeneousInclusion.Additive where map_add := rfl
instance : γ.homogeneousInclusion.Linear k where map_smul _ _ := rfl
instance : MonoidalPreadditive γ.Homogeneous := monoidalPreadditive_of_faithful γ.homogeneousInclusion
instance : MonoidalLinear k γ.Homogeneous := MonoidalLinear.ofFaithful k γ.homogeneousInclusion


theorem hom_eq_zero_of_ne {g h : G} {X Y : C} (p : γ.component g X) (q : γ.component h Y)
    (e : g ≠ h) (f : X ⟶ Y) : f = 0 := γ.grading.disjoint p q e f

def homogeneousGenerators : TensorGenerators k γ.Homogeneous C where
  functor := γ.homogeneousInclusion
  ff := fullyFaithfulInducedFunctor _
  generate X := by
    obtain ⟨R⟩ := γ.grading.decomposition.generates X
    let v (i : Fin R.n) : γ.Homogeneous := ⟨(R.idx i).index,(R.idx i).obj,(R.idx i).mem⟩
    refine ⟨R.n,v,⟨⟨biproduct.desc R.j,biproduct.lift R.p,?_,?_⟩⟩⟩
    · apply biproduct.hom_ext'
      intro i
      apply biproduct.hom_ext
      intro j
      erw [Category.comp_id,biproduct.ι_desc_assoc,Category.assoc,biproduct.lift_π]
      by_cases e : i = j
      · subst j; rw [biproduct.ι_π_self]; exact R.retract i
      · rw [biproduct.ι_π_ne _ e]; exact R.orth i j e
    · rw [biproduct.lift_desc]
      exact R.total

variable {B : Type (u+1)} [Category.{u} B] [Abelian B] [Linear k B]
    [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] (δ : LinearGrading k B G)

structure GradedEquivalence where
  equiv : C ≌ B
  [additive : equiv.functor.Additive]
  [linear : equiv.functor.Linear k]
  [monoidal : equiv.functor.Monoidal]
  preserves (g : G) (X : C) : γ.component g X → δ.component g (equiv.functor.obj X)

attribute [instance] GradedEquivalence.additive GradedEquivalence.linear GradedEquivalence.monoidal

variable {γ δ}
theorem GradedEquivalence.component_iff (e : γ.GradedEquivalence δ) (g : G) (X : C) :
    δ.component g (e.equiv.functor.obj X) ↔ γ.component g X := by
  refine ⟨fun h => ?_,e.preserves g X⟩
  apply γ.grading.detect
  intro i Y p a f
  exact e.equiv.functor.map_injective
    ((δ.hom_eq_zero_of_ne (e.preserves i Y p) h a (e.equiv.functor.map f)).trans
      (e.equiv.functor.map_zero _ _).symm)

end CatLib.LinearGrading
