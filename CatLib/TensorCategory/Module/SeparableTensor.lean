/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:24:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.SeparableFunctor

/-! # Products and braided tensor products of separable algebra objects

The tensor product of two separable algebra objects is separable in any
braided category. The proof sends the coordinatewise section through
the strong monoidal tensor functor. In particular there is no symmetry,
commutativity or exactness hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsSeparableAlgebraObject

open CategoryTheory MonoidalCategory MonObj
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]

/-- The monoid object in the Cartesian product category. -/
@[instance_reducible] def prodMonObj (A : C) (B : D) [MonObj A] [MonObj B] :
    MonObj (A, B) where
  one := CategoryTheory.Prod.mkHom η[A] η[B]
  mul := CategoryTheory.Prod.mkHom μ[A] μ[B]
  one_mul := Prod.ext (MonObj.one_mul A) (MonObj.one_mul B)
  mul_one := Prod.ext (MonObj.mul_one A) (MonObj.mul_one B)
  mul_assoc := Prod.ext (MonObj.mul_assoc A) (MonObj.mul_assoc B)

/-- The two sections give a section in the Cartesian product. -/
theorem prod {A : C} {B : D} [MonObj A] [MonObj B]
    (hA : IsSeparableAlgebraObject A) (hB : IsSeparableAlgebraObject B) :
    letI := prodMonObj A B
    IsSeparableAlgebraObject (A, B) := by
  obtain ⟨f, ⟨fl, fr⟩, fs⟩ := hA
  obtain ⟨g, ⟨gl, gr⟩, gs⟩ := hB
  exact ⟨CategoryTheory.Prod.mkHom f g, ⟨Prod.ext fl gl, Prod.ext fr gr⟩, Prod.ext fs gs⟩

/-- Separability is preserved under the braided tensor of algebras. -/
theorem tensor [BraidedCategory C] {A B : C} [MonObj A] [MonObj B]
    (hA : IsSeparableAlgebraObject A) (hB : IsSeparableAlgebraObject B) :
    IsSeparableAlgebraObject (A ⊗ B) := by
  let := prodMonObj A B
  exact map (MonoidalCategory.tensor C) (A, B) (hA.prod hB)

end CatLib.IsSeparableAlgebraObject
