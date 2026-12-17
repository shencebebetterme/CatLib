/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:53:53 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # Isocategorical finite groups (EGNO §9.18.1) -/

@[expose] public section
namespace CatLib
open CategoryTheory

/-- The equivalence is complex linear and monoidal. There is no requirement
that it preserve the canonical symmetries on the representation categories. -/
def Isocategorical (G H : Type) [Group G] [Finite G] [Group H] [Finite H] : Prop :=
  ∃ (E : FDRep ℂ G ≌ FDRep ℂ H) (_ : E.functor.Additive) (_ : E.functor.Monoidal),
    E.functor.Linear ℂ

/-- The order is already determined by the fusion category, by the global
Frobenius–Perron dimension calculation of §6. -/
theorem Isocategorical.card_eq {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (h : Isocategorical G H) : Nat.card G = Nat.card H := by
  obtain ⟨E, _, _, _⟩ := h
  have dim := fusionGlobalFPDim_equivalence ℂ E
  rw [FiniteGroupRepresentations.globalFPDim, FiniteGroupRepresentations.globalFPDim] at dim
  exact_mod_cast dim

end CatLib
