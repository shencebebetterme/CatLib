/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:47:58 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.IntrinsicDimension

/-! # Pseudo-unitarity of complex representations of a finite group (EGNO 9.4.5) -/

@[expose] public section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory FusionCenter

/-- Both dimensions of Rep(G) are the order of G. -/
theorem pseudoUnitary (G : Type) [Group G] [Finite G] : IsPseudoUnitary (FDRep ℂ G) := by
  let := Fintype.ofFinite G
  let := SimpleClass.fintype ℂ (FDRep ℂ G)
  let e := simpleDoubleDualIso (C := FDRep ℂ G) ℂ
  refine ⟨e, ?_⟩
  rw [globalCategoricalDim, globalFPDim, Nat.card_eq_fintype_card, Complex.ofReal_natCast]

end CatLib.FiniteGroupRepresentations
