/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Restriction of graded vector spaces with twisted associator to the kernel of a
homomorphism.
-/
public import Canon.Lemmas.TensorCat.Equivalence.Linear
public import Canon.Lemmas.TensorCat.VecG.Fusion
public import Canon.TensorCat.Functor
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Solvable

@[expose] public section
/-! # Pulling a cocycle back, and the trivial component of a grading of `Vec_G^ω` -/

universe u v v' w u₁ v₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace groupCohomology

variable {H G M : Type*} [Group H] [Group G] [CommGroup M]

/-- A 3-cocycle composed with a group homomorphism in each argument is a 3-cocycle. -/
theorem IsMulCocycle₃B.comp_hom {ω : G → G → G → M} (h : IsMulCocycle₃B ω) (f : H →* G) :
    IsMulCocycle₃B fun a b c => ω (f a) (f b) (f c) := by
  intro a b c d
  simpa only [map_mul] using h (f a) (f b) (f c) (f d)

/-- The pullback of a 3-cocycle on `G` along a group homomorphism `f : H →* G`: the
3-cocycle `(a, b, c) ↦ ω (f a) (f b) (f c)` on `H`. -/
def mulCocycles₃.comap (f : H →* G) (ω : mulCocycles₃ G M) : mulCocycles₃ H M :=
  ⟨fun a b c => ω.1 (f a) (f b) (f c), (groupCohomology.mem_mulCocycles₃.1 ω.2).comp_hom f⟩

end groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [Group G] {Z : Type w} [Group Z]
  (φ : G →* Z) (ω : mulCocycles₃ G kˣ)

section Transport

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

end Transport

end VecG

end TensorCat
