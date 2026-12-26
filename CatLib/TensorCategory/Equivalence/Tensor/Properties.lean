/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Equivalence.Tensor.
-/
module
/-
Multitensor, tensor, multifusion and fusion categories are invariant under tensor
equivalence.
-/
public import CatLib.TensorCategory.Equivalence.Linear.Properties
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.Functor.Equivalence.Properties

@[expose] public section
open CatLib
/-! # Tensor equivalences preserve the classes of tensor categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace IsTensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A category tensor equivalent to a multifusion category is a multifusion category. -/
theorem isMultifusion (h : IsTensorEquivalent k C D) [AdmitsMultifusion k C] :
    AdmitsMultifusion k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact AdmitsMultifusion.of_equivalence k e

end IsTensorEquivalent

end CatLib.TensorCategory
