/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:16:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ExternalEnd

/-!
# Evaluating tensor powers of the endomorphism algebra (EGNO 5.2.1)

Corepresentability supplies a single vector on which evaluation identifies
the algebra of natural endomorphisms, as a vector space, with one fiber.
Tensoring this linear equivalence detects equality in each tensor power.
These tests do not require a tensor structure or faithfulness of the functor.
-/

@[expose] public section
namespace CatLib.FiberEnd
open CategoryTheory Limits
open scoped TensorProduct

universe w

section
variable (k : Type w) [CommRing k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)

/-- Natural endomorphisms agree if they agree on every vector of every fiber. -/
theorem ext {a b : End F} (h : ∀ (X : C) (x : F.obj X),
    endEvaluation F X x a = endEvaluation F X x b) : a = b :=
  End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext (h X))))

end

variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] (F : C ⥤ ModuleCat.{w} k) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- Evaluation at the universal vector of a corepresenting object is bijective. -/
theorem exists_bijective_evaluation :
    ∃ (P : C) (x : F.obj P), Function.Bijective (endEvaluation F P x) := by
  obtain ⟨P, E, hE⟩ := FiniteLeftAdjoint.vectorFunctor_represented k F
  exact ⟨P, E P (𝟙 P), endEvaluation_bijective F E hE⟩

/-- The reconstructed algebra is finite dimensional because one fiber is. -/
theorem finiteDimensional : FiniteDimensional k (End F) := by
  obtain ⟨P, x, h⟩ := exists_bijective_evaluation k F
  exact FiniteDimensional.of_injective (endEvaluation F P x) h.injective

/-- Test equality of two tensors on pairs of fiber vectors. -/
theorem tensor₂_ext {a b : End F ⊗[k] End F}
    (h : ∀ (X Y : C) (x : F.obj X) (y : F.obj Y),
      TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) a =
        TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) b) : a = b := by
  obtain ⟨P, x, hx⟩ := exists_bijective_evaluation k F
  exact (TensorProduct.map_bijective hx hx).injective (h P P x x)

/-- Test coassociativity after reassociating the tensors to the right. -/
theorem tensor_ext {a b : End F ⊗[k] (End F ⊗[k] End F)}
    (h : ∀ (X Y Z : C) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
      TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) a =
      TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) b) : a = b := by
  obtain ⟨P, x, hx⟩ := exists_bijective_evaluation k F
  exact (TensorProduct.map_bijective hx (TensorProduct.map_bijective hx hx)).injective
    (h P P P x x x)

/-- The corresponding test for the left-associated third tensor power. -/
theorem tensorLeft_ext {a b : (End F ⊗[k] End F) ⊗[k] End F}
    (h : ∀ (X Y Z : C) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
      TensorProduct.map (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y))
        (endEvaluation F Z z) a =
      TensorProduct.map (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y))
        (endEvaluation F Z z) b) : a = b := by
  obtain ⟨P, x, hx⟩ := exists_bijective_evaluation k F
  exact (TensorProduct.map_bijective (TensorProduct.map_bijective hx hx) hx).injective
    (h P P P x x x)

end CatLib.FiberEnd
