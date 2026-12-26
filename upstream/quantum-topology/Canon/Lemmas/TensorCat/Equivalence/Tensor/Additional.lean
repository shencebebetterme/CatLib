/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.Equivalence.Tensor.
-/
module
/-
Multitensor, tensor, multifusion and fusion categories are invariant under tensor
equivalence.
-/
public import Canon.Lemmas.TensorCat.Equivalence.Linear.Additional
public import Canon.Lemmas.TensorCat.Equivalence.Tensor
public import Canon.Lemmas.TensorCat.Functor.Additional

@[expose] public section
/-! # Tensor equivalences preserve the classes of tensor categories -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace IsTensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A category tensor equivalent to a tensor category is a tensor category. -/
theorem isTensor (h : IsTensorEquivalent k C D) [IsTensor k C] : IsTensor k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsTensor.of_equivalence k e

/-- Tensor equivalent categories are tensor categories together. -/
theorem isTensor_iff (h : IsTensorEquivalent k C D) : IsTensor k C ↔ IsTensor k D :=
  ⟨fun _ => h.isTensor, fun _ => h.symm.isTensor⟩

/-- A category tensor equivalent to a multifusion category is a multifusion category. -/
theorem isMultifusion (h : IsTensorEquivalent k C D) [IsMultifusion k C] :
    IsMultifusion k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsMultifusion.of_equivalence k e

/-- Tensor equivalent categories are multifusion categories together. -/
theorem isMultifusion_iff (h : IsTensorEquivalent k C D) :
    IsMultifusion k C ↔ IsMultifusion k D :=
  ⟨fun _ => h.isMultifusion, fun _ => h.symm.isMultifusion⟩

end IsTensorEquivalent

end TensorCat
