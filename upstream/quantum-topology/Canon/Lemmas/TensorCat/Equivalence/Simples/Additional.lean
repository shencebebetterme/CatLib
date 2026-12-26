/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.Equivalence.Simples.
-/
module
/-
Classes of simple objects, rank and fusion multiplicities under equivalences.
-/
public import Canon.Lemmas.TensorCat.Equivalence.Simples
public import Canon.Lemmas.TensorCat.Equivalence.Tensor.Additional
public import Canon.Lemmas.TensorCat.SimpleClassDual.Additional

@[expose] public section
/-! # Simple classes, rank and fusion multiplicities under an equivalence -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Classes

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- The bijection of simple classes induced by an equivalence is `[X] ↦ [F X]`. -/
theorem SimpleClass.equivOfEquivalence_apply (e : C ≌ D) (a : SimpleClass C) :
    SimpleClass.equivOfEquivalence e a = SimpleClass.map e.functor a :=
  rfl

/-- The map `[X] ↦ [F X]` induced by an equivalence on simple classes is bijective. -/
theorem SimpleClass.map_bijective (F : C ⥤ D) [F.IsEquivalence] :
    Function.Bijective (SimpleClass.map F) :=
  (SimpleClass.equivOfEquivalence F.asEquivalence).bijective

/-- Equivalent categories have the same rank. -/
theorem rank_eq_of_equivalence (e : C ≌ D) : rank C = rank D :=
  Nat.card_congr (SimpleClass.equivOfEquivalence e)

end Classes

namespace IsTensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Tensor equivalent categories have the same rank. -/
theorem rank_eq (h : IsTensorEquivalent k C D) : rank C = rank D := by
  obtain ⟨F, _, _, hE⟩ := h
  exact rank_eq_of_equivalence F.asEquivalence

end IsTensorEquivalent

end TensorCat
