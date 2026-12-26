/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.GlobalDimPositive
public import CatLib.Modular.Balancing
public import CatLib.Modular.MuegerCriterion

@[expose] public section
open CatLib
/-! # Non-degeneracy from twists -/

open CategoryTheory MonoidalCategory ExactPairing

namespace CatLib.FusionCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonStructure C] [IsFusionCategory k C]

/-- A pre-modular category in characteristic zero without non-trivial transparent simple objects
is modular. -/
theorem isModularCategory_of_not_muegerCentre
    (h : ∀ X : C, Simple X → ¬ Nonempty (X ≅ 𝟙_ C) → ¬ muegerCentre C X) :
    IsModularCategory k C where
  isUnit_sMatrix := by
    have := IsMultifusionCategory.schur k (C := C)
    intro _
    refine (isUnit_sMatrix_iff k).2 ⟨?_, ?_⟩
    · rw [← globalDim_eq_sum_qdim_sq]
      exact globalDim_ne_zero_of_charZero k
    · exact hasTrivialMuegerCentre_of_simple fun X hX hmX => by
        by_contra hne
        exact h X hX hne hmX

end CatLib.FusionCategory
