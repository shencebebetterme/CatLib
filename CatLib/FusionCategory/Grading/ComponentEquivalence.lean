/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:02:07 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TaggedModels

/-! # Recognizing homogeneous components on simple objects

Let `J : H ⥤ C` be a fully faithful additive functor into a graded fusion
category with `J(X) ∈ C_{d(X)}`. If each fiber of `d` admits finite sums
and every simple of `C` lifts to `H`, then `H_g ≌ C_g`. A lift of a simple
necessarily has the correct degree. There is no tensor structure required
on `H`, and sums between different fibers need not exist.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- In a semisimple abelian target, an additive functor from a category
with finite sums is essentially surjective once its image contains all
simple objects. The empty sum accounts for the zero object. -/
theorem essSurj_of_simple_lifts {A D : Type*} [Category* A] [Category* D]
    [Preadditive A] [HasFiniteBiproducts A] [Abelian D] (F : A ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) (lifts : ∀ Y : D, Simple Y → F.essImage Y) :
    F.EssSurj := by
  constructor
  intro Y
  obtain ⟨n,V,s,⟨e⟩⟩ := ss Y
  let U (i : Fin n) := (lifts (V i) (s i)).witness
  exact ⟨⨁ U,⟨F.mapBiproduct U ≪≫ biproduct.mapIso (fun i => (lifts (V i) (s i)).getIso)
    ≪≫ e.symm⟩⟩

/-- When finite sums are supplied by a model `A ≌ H`, they can be taken
in `A`. This avoids a choice of biproducts on `H` itself. -/
theorem GradedAdjoints.FiniteModel.essSurj_of_simples {k : Type*} [Field k]
    {H D : Type*} [Category* H] [Category* D] [Preadditive H] [Linear k H] [Abelian D]
    (m : GradedAdjoints.FiniteModel k H) (F : H ⥤ D) [F.Additive]
    (ss : ∀ Y : D, IsFiniteSemisimple Y) (lifts : ∀ Y : D, Simple Y → F.essImage Y) :
    F.EssSurj := by
  have surj := essSurj_of_simple_lifts (m.equiv.functor ⋙ F) ss (fun Y h =>
    Functor.essImage_comp_apply_of_essSurj.mpr (lifts Y h))
  exact ⟨fun Y => Functor.essImage_comp_apply_of_essSurj.mp (surj.mem_essImage Y)⟩

namespace FusionGrading
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
  {H : Type*} [Category* H] (γ : FusionGrading k C G) (d : H → G) (J : H ⥤ C)
  (ff : J.FullyFaithful) (h : ∀ X, γ.component k C (d X) (J.obj X))

/-- Restrict a degree-preserving functor to `J_g : H_g ⥤ C_g`. -/
def componentFunctor (g : G) :
    (GradedAdjoints.fiber d g).FullSubcategory ⥤ γ.Component g :=
  (γ.component k C g).lift ((GradedAdjoints.fiber d g).ι ⋙ J) fun X => by
    change γ.component k C g (J.obj X.obj)
    exact (congrArg (fun t => γ.component k C t (J.obj X.obj)) X.property).mp (h X.obj)

@[simp] theorem componentFunctor_obj (g : G) (X : (GradedAdjoints.fiber d g).FullSubcategory) :
    ((γ.componentFunctor d J h g).obj X).obj = J.obj X.obj := rfl

@[simp] theorem componentFunctor_map (g : G) {X Y : (GradedAdjoints.fiber d g).FullSubcategory}
    (f : X ⟶ Y) : ((γ.componentFunctor d J h g).map f).hom = J.map f.hom := rfl

/-- Full faithfulness of `J` restricts to every component. -/
def componentFunctorFullyFaithful (g : G) : (γ.componentFunctor d J h g).FullyFaithful where
  preimage f := ObjectProperty.homMk (ff.preimage f.hom)
  map_preimage f := ObjectProperty.hom_ext _ (ff.map_preimage f.hom)
  preimage_map f := ObjectProperty.hom_ext _ (ff.preimage_map f.hom)

include h in
/-- The degree of a lift of a simple object is forced by its image. -/
theorem degree_of_simple_lift {X : H} {i : SimpleClass C} (e : i.rep ≅ J.obj X) :
    d X = γ.degree i :=
  ((γ.component_simple_rep _ i).mp ((γ.component k C _).prop_of_iso e.symm (h X))).symm

variable [Preadditive H] [J.Additive]

instance (g : G) : (γ.componentFunctor d J h g).Additive :=
  ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ J.map_add⟩

instance [Linear k H] [J.Linear k] (g : G) : (γ.componentFunctor d J h g).Linear k :=
  ⟨fun f c => ObjectProperty.hom_ext _ (J.map_smul c f.hom)⟩

variable [Linear k H]
  (models : ∀ g, GradedAdjoints.FiniteModel k (GradedAdjoints.fiber d g).FullSubcategory)
  (lifts : ∀ i : SimpleClass C, ∃ X, Nonempty (i.rep ≅ J.obj X))

include models lifts in
/-- The essential image in each degree contains all objects, by taking
finite sums of the lifts of its simple objects. -/
theorem componentFunctorEssSurj (g : G) : (γ.componentFunctor d J h g).EssSurj := by
  apply (models g).essSurj_of_simples _ (γ.componentSemisimple g)
  intro Y s
  let := γ.simple_underlying Y
  let i := SimpleClass.of Y.obj
  let e : i.rep ≅ Y.obj := SimpleClass.repOfIso Y.obj
  obtain ⟨X,⟨a⟩⟩ := lifts i
  have hi := (γ.component_simple_rep g i).mp ((γ.component k C g).prop_of_iso e.symm Y.property)
  have hg := (γ.degree_of_simple_lift d J h a).trans hi
  exact ⟨⟨X,hg⟩,⟨(γ.component k C g).isoMk (a.symm ≪≫ e)⟩⟩

/-- A fully faithful additive functor lifting the ambient simples identifies
each fiber `H_g` with the actual homogeneous subcategory `C_g`. -/
def componentEquivalence (g : G) :
    (GradedAdjoints.fiber d g).FullSubcategory ≌ γ.Component g := by
  let p := γ.componentFunctorFullyFaithful d J ff h g
  letI : (γ.componentFunctor d J h g).IsEquivalence :=
    { full := p.full
      faithful := p.faithful
      essSurj := γ.componentFunctorEssSurj d J h models lifts g }
  exact (γ.componentFunctor d J h g).asEquivalence

instance (g : G) : (γ.componentEquivalence d J ff h models lifts g).functor.Additive :=
  inferInstanceAs (γ.componentFunctor d J h g).Additive

instance [J.Linear k] (g : G) :
    (γ.componentEquivalence d J ff h models lifts g).functor.Linear k :=
  inferInstanceAs ((γ.componentFunctor d J h g).Linear k)

@[simp] theorem componentEquivalence_obj (g : G) (X : (GradedAdjoints.fiber d g).FullSubcategory) :
    ((γ.componentEquivalence d J ff h models lifts g).functor.obj X).obj = J.obj X.obj := rfl

@[simp] theorem componentEquivalence_map (g : G) {X Y : (GradedAdjoints.fiber d g).FullSubcategory}
    (f : X ⟶ Y) : ((γ.componentEquivalence d J ff h models lifts g).functor.map f).hom =
      J.map f.hom := rfl

end FusionGrading
end CatLib
