/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Formal finite sums of objects and 1-morphisms of a linear Gray category.
-/
public import CatLib.TwoCategory.Classification.Gray.Family.Dense
public import CatLib.TwoCategory.Classification.Gray.FormalSum.Dense

@[expose] public section
/-!
# Formal sums in linear Gray categories

Finite direct sums of objects and of 1-morphisms are added to a linear Gray category.

* `CatLib.HigherCategory.GrayCategories.sums`: the linear Gray categories with formal sums, as a functor.
* `CatLib.HigherCategory.GrayCategories.sumsInclusion`: the inclusion.
* `CatLib.HigherCategory.GrayCategories.isAdditivelyDense_sumsInclusion`: it is additively dense.
* `CatLib.HigherCategory.GrayCategories.directSum`: the direct sums of objects.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory CatLib.TwoCategory Limits

namespace CatLib.HigherCategory.GrayCategories

open MultifusionClassification (IsAdditivelyDense)

variable {k : Type w} [Field k] {ι : Type}

/-- The linear Gray categories with formal sums of objects and 1-morphisms. -/
def sums : LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι :=
  Family.functor ⋙ FormalSum.functor

/-- The inclusion of a linear Gray category in the one with formal sums. -/
def sumsInclusion : 𝟭 (LinearGrayCat.{w, u} k ι) ⟶ sums where
  app D := Family.inclusion.app D ≫ FormalSum.inclusion.app (Family.functor.obj D)
  naturality _ _ _ := rfl

variable (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- The inclusion is bijective on 2-morphisms. -/
theorem sumsInclusion_bijective (x y : D.hom i j) :
    (((sumsInclusion.app D).fn i j).map x y).Full ∧
      (((sumsInclusion.app D).fn i j).map x y).Faithful := by
  obtain ⟨_, _⟩ := Family.inclusion_bijective D x y
  obtain ⟨_, _⟩ := FormalSum.inclusion_bijective (Family.functor.obj D)
    ((Family.inclusion.app D).obj i j x) ((Family.inclusion.app D).obj i j y)
  exact ⟨inferInstanceAs (((Family.inclusion.app D).fn i j).map x y ⋙
    ((FormalSum.inclusion.app (Family.functor.obj D)).fn i j).map _ _).Full,
    inferInstanceAs (((Family.inclusion.app D).fn i j).map x y ⋙
      ((FormalSum.inclusion.app (Family.functor.obj D)).fn i j).map _ _).Faithful⟩

/-- The inclusion is additively dense. -/
theorem isAdditivelyDense_sumsInclusion : IsAdditivelyDense (sumsInclusion.app D) :=
  (Family.isAdditivelyDense_inclusion D).comp (FormalSum.isAdditivelyDense_inclusion _)

/-- There are finite direct sums of 1-morphisms. -/
theorem hasFiniteBiproducts_sums (x y : (sums.obj D).hom i j) : HasFiniteBiproducts (x ⟶ y) :=
  FormalSum.hasFiniteBiproducts_hom _ x y

/-- The direct sum of finitely many objects. -/
def directSum {n : ℕ} (x : Fin n → D.hom i j) :
    CatLib.TwoCategory.DirectSum
      (fun s => ((sumsInclusion.app D).obj i j (x s) : (sums.obj D).hom i j))
      (⟨n, x⟩ : Family (D.hom i j)) :=
  let F := (FormalSum.inclusion.app (Family.functor.obj D)).fn i j
  letI := hasFiniteBiproducts_sums D (i := i) (j := j)
  Family.directSum (B := D.hom i j) ⟨n, x⟩ (C := (sums.obj D).hom i j) F

end CatLib.HigherCategory.GrayCategories
