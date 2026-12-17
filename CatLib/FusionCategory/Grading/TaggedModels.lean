/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:57:09 +08:00
-/
module

public import CatLib.TensorCategory.Extension.GradedAdjoints
public import CatLib.FusionCategory.Grading.HomogeneousEnvelope

/-! # Finite semisimple models for the fibers of a tagged grading

For a fusion grading `γ`, the usual homogeneous subcategory `C_g`
is linearly equivalent to the fiber over `g` of the tagged union.
Consequently the two tensor translations have adjoints already on
homogeneous objects, before taking the additive envelope.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- Adding the tag `g` identifies the ordinary component with the fiber of
the degree map, including its own tagged zero object. -/
def taggedInclusion (g : G) : γ.Component g ⥤
    (GradedAdjoints.fiber (fun X : γ.Homogeneous => X.degree) g).FullSubcategory where
  obj X := ⟨⟨g,X.obj,X.property⟩,rfl⟩
  map f := ObjectProperty.homMk (InducedCategory.homMk f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (g : G) : (γ.taggedInclusion g).Additive where map_add := rfl
instance (g : G) : (γ.taggedInclusion g).Linear k where map_smul _ _ := rfl

instance (g : G) : (γ.taggedInclusion g).IsEquivalence where
  faithful := ⟨fun p => (γ.component k C g).hom_ext (congrArg (fun f => f.hom.hom) p)⟩
  full := ⟨fun f => ⟨ObjectProperty.homMk f.hom.hom,rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨a,X,h⟩,e⟩
    change a = g at e
    subst a
    exact ⟨⟨X,h⟩,⟨Iso.refl _⟩⟩⟩

/-- Each tagged fiber has the finite semisimple model `C_g`. -/
def taggedModel (g : G) : GradedAdjoints.FiniteModel k
    (GradedAdjoints.fiber (fun X : γ.Homogeneous => X.degree) g).FullSubcategory where
  A := γ.Component g
  ss := γ.componentSemisimple g
  equiv := (γ.taggedInclusion g).asEquivalence
  additive := inferInstanceAs (γ.taggedInclusion g).Additive
  map_linear := inferInstanceAs ((γ.taggedInclusion g).Linear k)

/-- Maps between distinct tags vanish, even for gradings that are not faithful. -/
theorem tagged_orthogonal {X Y : γ.Homogeneous} (f : X ⟶ Y) (h : X.degree ≠ Y.degree) : f = 0 :=
  InducedCategory.hom_ext (γ.hom_eq_zero_of_ne X.member Y.member h f.hom)

/-- Both adjoints to right tensor multiplication exist on tagged objects. -/
theorem homogeneous_tensorRight_adjoints (X : γ.Homogeneous) :
    (tensorRight X).IsLeftAdjoint ∧ (tensorRight X).IsRightAdjoint :=
  GradedAdjoints.tensorRight_adjoints k (fun Y : γ.Homogeneous => Y.degree) (fun _ _ => rfl)
    γ.tagged_orthogonal γ.taggedModel X

/-- Both adjoints to left tensor multiplication exist on tagged objects. -/
theorem homogeneous_tensorLeft_adjoints (X : γ.Homogeneous) :
    (tensorLeft X).IsLeftAdjoint ∧ (tensorLeft X).IsRightAdjoint :=
  GradedAdjoints.tensorLeft_adjoints k (fun Y : γ.Homogeneous => Y.degree) (fun _ _ => rfl)
    γ.tagged_orthogonal γ.taggedModel X

end CatLib.FusionGrading
