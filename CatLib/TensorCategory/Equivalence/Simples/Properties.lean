/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Equivalence.Simples.
-/
module
/-
Classes of simple objects, rank and fusion multiplicities under equivalences.
-/
public import CatLib.TensorCategory.Equivalence.Simples
public import CatLib.TensorCategory.Equivalence.Tensor.Properties
public import CatLib.TensorCategory.SimpleClassInvolution.Properties

@[expose] public section
open CatLib
/-! # Simple classes, rank and fusion multiplicities under an equivalence -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Classes

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- The bijection of simple classes induced by an equivalence is `[X] ↦ [F X]`. -/
theorem _root_.CatLib.SimpleClass.equivOfEquivalence_apply (e : C ≌ D) (a : SimpleClass C) :
    SimpleClass.equivOfEquivalence e a = SimpleClass.mapEquivalence e.functor a :=
  rfl

/-- The map `[X] ↦ [F X]` induced by an equivalence on simple classes is bijective. -/
theorem _root_.CatLib.SimpleClass.map_bijective (F : C ⥤ D) [F.IsEquivalence] :
    Function.Bijective (SimpleClass.mapEquivalence F) :=
  (SimpleClass.equivOfEquivalence F.asEquivalence).bijective

/-- Equivalent categories have the same rank. -/
theorem rank_eq_of_equivalence (e : C ≌ D) : simpleRank C = simpleRank D :=
  Nat.card_congr (SimpleClass.equivOfEquivalence e)

end Classes

namespace IsTensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Tensor equivalent categories have the same rank. -/
theorem rank_eq (h : IsTensorEquivalent k C D) : simpleRank C = simpleRank D := by
  obtain ⟨F, _, _, hE⟩ := h
  exact rank_eq_of_equivalence F.asEquivalence

end IsTensorEquivalent

end CatLib.TensorCategory
