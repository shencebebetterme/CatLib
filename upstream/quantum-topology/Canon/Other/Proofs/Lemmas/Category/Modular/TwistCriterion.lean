/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
public import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
public import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion

@[expose] public section
/-! # Non-degeneracy from twists -/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]

/-- A pre-modular category in characteristic zero without non-trivial transparent simple objects
is modular. -/
theorem isModularCategory_of_not_muegerCentre
    (h : ∀ X : C, Simple X → ¬ Nonempty (X ≅ 𝟙_ C) → ¬ muegerCentre C X) :
    IsModularCategory k C where
  isUnit_sMatrix := by
    intro _
    refine (isUnit_sMatrix_iff k).2 ⟨?_, ?_⟩
    · rw [← globalDim_eq_sum_qdim_sq]
      exact globalDim_ne_zero_of_charZero k
    · exact hasTrivialMuegerCentre_of_simple fun X hX hmX => by
        by_contra hne
        exact h X hX hne hmX

end Canon
