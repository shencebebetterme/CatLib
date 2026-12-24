/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:32:42 +08:00
-/
module

public import CatLib.CategoryTheory.BoundedDerived

/-! # Chen, Proposition 4.1

The comparison from bounded complexes of algebras to algebras for
the bounded derived monad is a triangle equivalence. The only inputs
are an exact monad on an abelian category and a bimodule section of
its multiplication. The two universes for the localizations are independent.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadSeparation

open CategoryTheory Limits Pretriangulated DerivedCategory FunctorSeparation

universe w w'
variable {C : Type*} [Category* C] [Abelian C] (T : Monad C)
  [(T : C ⥤ C).Additive] [PreservesFiniteLimits (T : C ⥤ C)]
  [PreservesFiniteColimits (T : C ⥤ C)]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} T.Algebra]

attribute [local instance] free_preservesFiniteLimits
local instance : T.free.IsLeftAdjoint := T.adj.isLeftAdjoint
local instance : T.free.Additive := T.free.additive_of_preserves_binary_products

/-- The monad on `Dᵇ(C)` defined by the derived free-forgetful adjunction. -/
def boundedMonad : Monad (Bounded C) := (BoundedDerived.adjunction T.adj).toMonad

instance boundedMonad_additive : (boundedMonad T : Bounded C ⥤ Bounded C).Additive :=
  inferInstanceAs (BoundedDerived.map T.free ⋙ BoundedDerived.map T.forget).Additive

/-- On underlying objects this is the same as deriving `T` term by term.
The natural isomorphism is the composition constraint of derivation. -/
def boundedMonadIso :
    (boundedMonad T : Bounded C ⥤ Bounded C) ⋙ Bounded.ι ≅
      Bounded.ι ⋙ (T : C ⥤ C).mapDerivedCategory :=
  CategoryTheory.Functor.isoWhiskerLeft Bounded.ι (CategoryTheory.Functor.mapDerivedCategoryCompIso T.free T.forget)

/-- The comparison sends a complex of algebras to its underlying
complex with action induced by the derived counit. -/
def boundedComparison : Bounded T.Algebra ⥤ (boundedMonad T).Algebra :=
  Monad.comparison (BoundedDerived.adjunction T.adj)

variable {T} (s : MonadSeparation T)
include s

/-- Both the bimodule section of the derived multiplication and the
equivalence `Dᵇ(T.Algebra) ≌ (boundedMonad T).Algebra` follow from
the retraction of the counit. -/
theorem bounded_comparison :
    Nonempty (MonadSeparation (boundedMonad T)) ∧ (boundedComparison T).IsEquivalence :=
  (iff_monadic (BoundedDerived.adjunction T.adj)).mp
    ⟨BoundedDerived.separation T.adj (ofRetract s.counitSection _ s.counitSection_counit)⟩

/-- A triangle of bounded complexes of algebras is distinguished iff
its underlying triangle in the bounded derived category is. -/
theorem bounded_forget_distinguished_iff (S : Triangle (Bounded T.Algebra)) :
    (BoundedDerived.map T.forget).mapTriangle.obj S ∈ distTriang (Bounded C) ↔
      S ∈ distTriang (Bounded T.Algebra) :=
  BoundedDerived.distinguished_iff T.adj (ofRetract s.counitSection _ s.counitSection_counit) S

/-- Chen, Proposition 4.1. The comparison is a triangle equivalence
for the triangulation detected by the underlying bounded complexes. -/
def boundedTriangleComparison :
    TriangleComparison (boundedComparison T) (boundedMonad T).forget :=
  BoundedDerived.comparison T.adj (ofRetract s.counitSection _ s.counitSection_counit)

end CatLib.MonadSeparation
