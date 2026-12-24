/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:09:21 +08:00
-/
module

public import CatLib.CategoryTheory.DerivedSeparation
public import CatLib.CategoryTheory.TriangleTransport
public import CatLib.CategoryTheory.Abelian.MonadAlgebras

/-! # Derived comparison for exact separable monads

Chen, §4, Remark 4.2. Derive the free-forgetful adjunction itself,
so that the induced monad has the derived multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.FunctorSeparation
open CategoryTheory Limits Pretriangulated

variable {A B : Type*} [Category* A] [Category* B]
  [Preadditive A] [Preadditive B] [HasZeroObject A] [HasZeroObject B]
  [HasShift A ℤ] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated A] [Pretriangulated B] {F : A ⥤ B} {G : B ⥤ A}
  [F.Additive] [G.CommShift ℤ] [G.IsTriangulated] (adj : F ⊣ G)

local instance : (adj.toMonad : A ⥤ A).Additive := inferInstanceAs (F ⋙ G).Additive

/-- For a separable triangle right adjoint with idempotent complete domain,
the comparison is a triangle equivalence for the structure detected
by the forgetful functor on algebras. -/
def triangleComparison (s : FunctorSeparation G) [IsIdempotentComplete B] :
    TriangleComparison (Monad.comparison adj) adj.toMonad.forget := by
  have : (Monad.comparison adj).IsEquivalence := ((iff_monadic adj).mp ⟨s⟩).2
  have : (Monad.comparison adj).asEquivalence.functor.Additive := by
    change (Monad.comparison adj).Additive
    exact ⟨fun {X Y f g} => Monad.Algebra.Hom.ext (G.map_add (f := f) (g := g))⟩
  exact triangleComparisonOfEquivalence (Monad.comparison adj).asEquivalence s
    adj.toMonad.forget (Monad.comparisonForget adj).symm

end CatLib.FunctorSeparation

namespace CatLib.MonadSeparation
open CategoryTheory Limits Pretriangulated FunctorSeparation

universe w w'
variable {C : Type*} [Category* C] [Abelian C] (T : Monad C)
  [(T : C ⥤ C).Additive] [PreservesFiniteLimits (T : C ⥤ C)]
  [PreservesFiniteColimits (T : C ⥤ C)]

/-- The free functor is left exact because its composite with the
limit-creating forgetful functor is the original exact endofunctor. -/
theorem free_preservesFiniteLimits : PreservesFiniteLimits T.free := by
  let : PreservesFiniteLimits (T.free ⋙ T.forget) :=
    inferInstanceAs (PreservesFiniteLimits (T : C ⥤ C))
  exact preservesFiniteLimits_of_reflects_of_preserves T.free T.forget

attribute [local instance] free_preservesFiniteLimits
local instance : T.free.IsLeftAdjoint := T.adj.isLeftAdjoint
local instance : T.free.Additive := T.free.additive_of_preserves_binary_products

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} T.Algebra]

/-- The monad on `D(C)` obtained by deriving free and forgetful. -/
def derivedMonad : Monad (DerivedCategory C) := (derivedAdjunction T.adj).toMonad

/-- The comparison takes a complex of algebras to its underlying
complex equipped with the action induced by the counit. -/
def derivedComparison : DerivedCategory T.Algebra ⥤ (derivedMonad T).Algebra :=
  Monad.comparison (derivedAdjunction T.adj)

variable {T} (s : MonadSeparation T)
include s

/-- The derived monad is separable and comparison induces an
equivalence of idempotent completions. -/
theorem derived_comparison :
    Nonempty (MonadSeparation (derivedMonad T)) ∧
      (karoubiMap (derivedComparison T)).IsEquivalence :=
  FunctorSeparation.derived_comparison T.adj
    (ofRetract s.counitSection _ s.counitSection_counit)

/-- Unbounded comparison in Chen, Remark 4.2. The target need not be
assumed idempotent complete. -/
theorem derived_equivalence [IsIdempotentComplete (DerivedCategory T.Algebra)] :
    (derivedComparison T).IsEquivalence :=
  derived_monadic T.adj (ofRetract s.counitSection _ s.counitSection_counit)

/-- Forgetting the action detects distinguished triangles already
on the uncompleted derived category of algebras. -/
theorem forget_distinguished_iff (S : Triangle (DerivedCategory T.Algebra)) :
    T.forget.mapDerivedCategory.mapTriangle.obj S ∈ distTriang (DerivedCategory C) ↔
      S ∈ distTriang (DerivedCategory T.Algebra) :=
  derived_distinguished_iff T.adj (ofRetract s.counitSection _ s.counitSection_counit) S

instance derivedMonad_additive : (derivedMonad T : DerivedCategory C ⥤ DerivedCategory C).Additive :=
  inferInstanceAs (T.free.mapDerivedCategory ⋙ T.forget.mapDerivedCategory).Additive

/-- Chen, Remark 4.2. The unbounded comparison is a triangle equivalence
with distinguished triangles detected on the underlying derived objects. -/
def derivedTriangleComparison [IsIdempotentComplete (DerivedCategory T.Algebra)] :
    TriangleComparison (derivedComparison T) (derivedMonad T).forget :=
  triangleComparison (derivedAdjunction T.adj)
    ((ofRetract s.counitSection _ s.counitSection_counit).derived T.adj)

end CatLib.MonadSeparation
