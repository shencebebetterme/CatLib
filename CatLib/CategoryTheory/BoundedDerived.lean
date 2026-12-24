/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:32:00 +08:00
-/
module

public import CatLib.CategoryTheory.BoundedSplitting
public import CatLib.CategoryTheory.DerivedMonad
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # Restricting derived adjunctions to bounded objects

For an exact functor `F`, represent a bounded object by a complex in
the same finite interval. Applying `F` termwise gives the same bounds.
The unit, counit and natural retraction of maps restrict along the
fully faithful inclusions.
-/

@[expose] public section
noncomputable section
namespace CatLib.BoundedDerived

open CategoryTheory Limits Pretriangulated DerivedCategory FunctorSeparation
open DerivedCategory.TStructure

universe w w'
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A bounded derived object can be represented in its given interval
`[a,b]`. Applying an exact functor preserves that interval. -/
theorem preserves_bounds (X : DerivedCategory C) (a b : ℤ) [X.IsGE a] [X.IsLE b] :
    (F.mapDerivedCategory.obj X).IsGE a ∧ (F.mapDerivedCategory.obj X).IsLE b := by
  obtain ⟨K, _, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE_of_isLE a b
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  let i : F.mapDerivedCategory.obj X ≅ Q.obj L :=
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K
  exact ⟨⟨L, i, inferInstance⟩, ⟨L, i, inferInstance⟩⟩

/-- The bounded derived functor of `F`, with its induced shift and
triangulated functor structures. -/
abbrev map : Bounded C ⥤ Bounded D :=
  t.bounded.lift (Bounded.ι (C := C) ⋙ F.mapDerivedCategory) (fun X => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
    obtain ⟨h₁, h₂⟩ := preserves_bounds F X.obj a b
    exact ⟨⟨a, h₁⟩, ⟨b, h₂⟩⟩)

variable {F} {G : D ⥤ C} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : F ⊣ G)

/-- The adjunction `Dᵇ(F) ⊣ Dᵇ(G)`, with the derived unit and counit
on the underlying objects. -/
def adjunction : map F ⊣ map G where
  unit :=
    { app X := ObjectProperty.homMk ((derivedAdjunction adj).unit.app X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ ((derivedAdjunction adj).unit.naturality f.hom) }
  counit :=
    { app X := ObjectProperty.homMk ((derivedAdjunction adj).counit.app X.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ ((derivedAdjunction adj).counit.naturality f.hom) }
  left_triangle_components X :=
    ObjectProperty.hom_ext _ ((derivedAdjunction adj).left_triangle_components X.obj)
  right_triangle_components X :=
    ObjectProperty.hom_ext _ ((derivedAdjunction adj).right_triangle_components X.obj)

/-- The derived retraction on Hom sets restricts to bounded objects. -/
def separation (s : FunctorSeparation G) : FunctorSeparation (map G) where
  lift f := ObjectProperty.homMk ((s.derived adj).lift f.hom)
  retract f := ObjectProperty.hom_ext _ ((s.derived adj).retract f.hom)
  pre f g := ObjectProperty.hom_ext _ ((s.derived adj).pre f.hom g.hom)
  post f g := ObjectProperty.hom_ext _ ((s.derived adj).post f.hom g.hom)

local instance : ((adjunction adj).toMonad : Bounded C ⥤ Bounded C).Additive :=
  inferInstanceAs (map F ⋙ map G).Additive

/-- The bounded derived comparison for any exact adjunction with
separable right adjoint is a triangle equivalence. -/
def comparison (s : FunctorSeparation G) :
    TriangleComparison (Monad.comparison (adjunction adj)) (adjunction adj).toMonad.forget :=
  triangleComparison (adjunction adj) (separation adj s)

include adj in
/-- The right adjoint detects distinguished triangles after bounded
derivation, by applying the Hom retraction to a cone comparison. -/
theorem distinguished_iff (s : FunctorSeparation G) (S : Triangle (Bounded D)) :
    (map G).mapTriangle.obj S ∈ distTriang (Bounded C) ↔ S ∈ distTriang (Bounded D) :=
  (separation adj s).map_distinguished_iff S

end CatLib.BoundedDerived
