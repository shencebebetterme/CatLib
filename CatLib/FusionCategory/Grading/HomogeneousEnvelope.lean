/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:48:16 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TensorGenerators
public import CatLib.FusionCategory.Grading.ComponentFactorSystem
public import CatLib.FusionCategory.Equivalence

/-! # Reconstruction from homogeneous objects

An extension is generated under finite sums by its homogeneous components.
The additive envelope of their tagged union is tensor equivalent to the
original fusion category. A comparison on the tags, with its tensorators,
extends across the whole category. See ENO, *Fusion categories and homotopy
theory*, §§6–8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  (γ : FusionGrading k C G)

/-- Forget the degree tag, keeping all ambient maps between homogeneous objects. -/
abbrev homogeneousInclusion : γ.Homogeneous ⥤ C := inducedFunctor (Tagged.obj (γ := γ))

instance : MonoidalCategoryStruct γ.Homogeneous where
  tensorObj := γ.homogeneousTensor
  whiskerLeft X _ _ f := InducedCategory.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ Y.obj)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨1,𝟙_ C,(γ.component k C 1).prop_unit⟩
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

/-- The distinguished homogeneous lift of a simple class has its actual degree. -/
def tagSimple (i : SimpleClass C) : γ.Homogeneous :=
  ⟨γ.degree i,i.rep,(γ.component_simple_rep _ i).mpr rfl⟩

/-- The associator used to compute the scalar obstruction is the associator on
the generating subcategory. -/
theorem homogeneous_associator (X Y Z : γ.Homogeneous) :
    γ.homogeneousReassociation.α X Y Z = (α_ X Y Z).hom := rfl

section
variable {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    (δ : FusionGrading k D G)

/-- An equivalence of graded categories is linear and strong monoidal, and sends
every object of degree `g` to degree `g`. -/
structure GradedEquivalence where
  equiv : C ≌ D
  [additive : equiv.functor.Additive]
  [linear : equiv.functor.Linear k]
  [monoidal : equiv.functor.Monoidal]
  preserves (g : G) (X : C) : γ.component k C g X → δ.component k D g (equiv.functor.obj X)

attribute [instance] GradedEquivalence.additive GradedEquivalence.linear GradedEquivalence.monoidal

variable {γ δ}

/-- A graded tensor equivalence reflects degrees as well as preserving them.
A nonzero simple summand of `X` remains nonzero in its image. -/
theorem GradedEquivalence.component_iff (e : γ.GradedEquivalence δ) (g : G) (X : C) :
    δ.component k D g (e.equiv.functor.obj X) ↔ γ.component k C g X := by
  refine ⟨fun h i hi => ?_,e.preserves g X⟩
  obtain ⟨f,hf⟩ := hi
  have hj := e.preserves _ _ ((γ.component_simple_rep (γ.degree i) i).mpr rfl)
  by_contra ne
  exact hf (e.equiv.functor.map_injective
    ((δ.hom_eq_zero_of_ne hj h ne (e.equiv.functor.map f)).trans
      (e.equiv.functor.map_zero _ _).symm))

variable {E : Type*} [Category* E] [FusionCategory k E] [Fintype (SimpleClass E)]
    {J : Type*} [Category* J] [FusionCategory k J] [Fintype (SimpleClass J)]
    {ν : FusionGrading k E G} {ρ : FusionGrading k J G}

namespace GradedEquivalence

/-- The identity equivalence preserves every homogeneous component. -/
def refl (γ : FusionGrading k C G) : γ.GradedEquivalence γ where
  equiv := CategoryTheory.Equivalence.refl
  additive := inferInstanceAs (𝟭 C).Additive
  linear := inferInstanceAs ((𝟭 C).Linear k)
  monoidal := inferInstanceAs (𝟭 C).Monoidal
  preserves _ _ := id

/-- The inverse is again graded since a graded equivalence reflects support. -/
def symm (e : γ.GradedEquivalence δ) : δ.GradedEquivalence γ where
  equiv := e.equiv.symm
  additive := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.equiv.inverse
    exact e.equiv.inverse.additive_of_preservesBinaryBiproducts
  linear := inferInstanceAs (e.equiv.inverse.Linear k)
  monoidal := e.equiv.inverseMonoidal
  preserves g Y h := (e.component_iff g _).mp
    ((δ.component k D g).prop_of_iso (e.equiv.counitIso.app Y).symm h)

/-- Compose the underlying linear monoidal equivalences in order. -/
def trans (e : γ.GradedEquivalence δ) (f : δ.GradedEquivalence ν) : γ.GradedEquivalence ν where
  equiv := e.equiv.trans f.equiv
  additive := inferInstanceAs (e.equiv.functor ⋙ f.equiv.functor).Additive
  linear := inferInstanceAs ((e.equiv.functor ⋙ f.equiv.functor).Linear k)
  monoidal := inferInstanceAs (e.equiv.functor ⋙ f.equiv.functor).Monoidal
  preserves g X h := f.preserves g _ (e.preserves g X h)

/-- Transport existence of graded equivalences along equivalences at both ends. -/
theorem congr (e : γ.GradedEquivalence δ) (f : ν.GradedEquivalence ρ) :
    Nonempty (δ.GradedEquivalence ρ) ↔ Nonempty (γ.GradedEquivalence ν) :=
  ⟨fun ⟨i⟩ => ⟨(e.trans i).trans f.symm⟩, fun ⟨i⟩ => ⟨(e.symm.trans i).trans f⟩⟩

end GradedEquivalence

end

section Large
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C]
  [FusionCategory k D] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
  (γ : FusionGrading k C G) (δ : FusionGrading k D G)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every object is a finite direct sum of homogeneous objects. -/
def homogeneousGenerators : TensorGenerators k γ.Homogeneous C where
  functor := γ.homogeneousInclusion
  ff := fullyFaithfulInducedFunctor _
  generate X := by
    obtain ⟨n,V,⟨e⟩⟩ := exists_rep_decomposition k X
    exact ⟨n,γ.tagSimple ∘ V,⟨e.symm⟩⟩

/-- Evaluation `[Xᵢ] ↦ ⨁ i, Xᵢ` reconstructs the full category, with its tensor product. -/
abbrev homogeneousEquivalence : Mat_ γ.Homogeneous ≌ C :=
  γ.homogeneousGenerators.envelope

/-- Data on the components alone. The tensorator compares multiplication on
every pair of components, subject to the unit and associativity diagrams. -/
structure HomogeneousComparison extends TensorGenerators k γ.Homogeneous D where
  preserves (X : γ.Homogeneous) : δ.component k D X.degree (functor.obj X)

variable {γ δ}

/-- Extend the comparison to a linear tensor equivalence on arbitrary direct sums. -/
def HomogeneousComparison.extend (h : γ.HomogeneousComparison δ) :
    γ.GradedEquivalence δ := by
  let t := γ.homogeneousGenerators.compare h.toTensorGenerators
  exact { equiv := t.equiv
          preserves := fun g X hx => (δ.component k D g).prop_of_iso
            (t.iso.app ⟨g,X,hx⟩).symm (h.preserves ⟨g,X,hx⟩) }

/-- Extension recovers the specified tensorators on all homogeneous objects
up to a monoidal natural isomorphism. -/
def HomogeneousComparison.comparison (h : γ.HomogeneousComparison δ) :
    γ.homogeneousInclusion ⋙ h.extend.equiv.functor ≅ h.functor :=
  (γ.homogeneousGenerators.compare h.toTensorGenerators).iso

instance (h : γ.HomogeneousComparison δ) : h.comparison.hom.IsMonoidal :=
  (γ.homogeneousGenerators.compare h.toTensorGenerators).compatible

/-- Restrict a graded equivalence to the homogeneous objects. -/
def GradedEquivalence.restrict (e : γ.GradedEquivalence δ) : γ.HomogeneousComparison δ where
  functor := γ.homogeneousInclusion ⋙ e.equiv.functor
  ff := (fullyFaithfulInducedFunctor _).comp e.equiv.fullyFaithfulFunctor
  generate Y := by
    obtain ⟨n,s,⟨j⟩⟩ := γ.homogeneousGenerators.generate (e.equiv.inverse.obj Y)
    exact ⟨n,s,⟨(e.equiv.functor.mapBiproduct (fun i => (s i).obj)).symm ≪≫
      e.equiv.functor.mapIso j ≪≫ e.equiv.counitIso.app Y⟩⟩
  preserves X := e.preserves X.degree X.obj X.member

/-- A degree-preserving tensor comparison on the homogeneous generators is
necessary and sufficient for equivalence of the graded fusion categories. -/
theorem gradedEquivalence_iff (γ : FusionGrading k C G) (δ : FusionGrading k D G) :
    Nonempty (γ.GradedEquivalence δ) ↔ Nonempty (γ.HomogeneousComparison δ) :=
  ⟨Nonempty.map GradedEquivalence.restrict,Nonempty.map HomogeneousComparison.extend⟩

/-- The marking of the neutral component among the homogeneous generators. -/
def neutralTags (γ : FusionGrading k C G) : γ.Component 1 ⥤ γ.Homogeneous where
  obj m := γ.tagComponent m
  map f := InducedCategory.homMk f.hom

instance (γ : FusionGrading k C G) : γ.neutralTags.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := InducedCategory.isoMk (Iso.refl _)
    μIso_hom_natural_left := by
      intro X Y f Z
      exact InducedCategory.hom_ext ((Category.comp_id (f.hom ▷ Z.obj)).trans (Category.id_comp _).symm)
    μIso_hom_natural_right := by
      intro X Y Z f
      exact InducedCategory.hom_ext ((Category.comp_id (Z.obj ◁ f.hom)).trans (Category.id_comp _).symm)
    associativity := fun X Y Z => by
      apply InducedCategory.hom_ext
      change 𝟙 _ ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
        (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := fun X => by
      apply InducedCategory.hom_ext
      change (λ_ X.obj).hom = 𝟙 _ ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
      simp
    right_unitality := fun X => by
      apply InducedCategory.hom_ext
      change (ρ_ X.obj).hom = X.obj ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
      simp }

variable (γ δ)

/-- Classification of comparisons with a fixed identification on the neutral component.
The right side only involves the homogeneous categories, their multiplication maps and the
tensorators comparing those maps. The left side retains the neutral marking up to a
monoidal natural isomorphism. -/
theorem gradedEquivalence_over_iff (J : γ.Component 1 ⥤ D) [J.Monoidal] :
    (∃ e : γ.GradedEquivalence δ, ∃ i :
      γ.neutralTags ⋙ γ.homogeneousInclusion ⋙ e.equiv.functor ≅ J, i.hom.IsMonoidal) ↔
    (∃ h : γ.HomogeneousComparison δ, ∃ i : γ.neutralTags ⋙ h.functor ≅ J, i.hom.IsMonoidal) := by
  constructor
  · rintro ⟨e,i,hi⟩
    exact ⟨e.restrict,i,hi⟩
  · rintro ⟨h,i,hi⟩
    exact ⟨h.extend, Functor.isoWhiskerLeft γ.neutralTags h.comparison ≪≫ i,
      (inferInstance : (Functor.whiskerLeft γ.neutralTags h.comparison.hom ≫ i.hom).IsMonoidal)⟩

end Large
end CatLib.FusionGrading
