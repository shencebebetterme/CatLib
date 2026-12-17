/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:26:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Generation.Words
public import CatLib.HopfAlgebra.Generation.Length

/-! # Pointed Hopf algebras and length-two tensor generation (EGNO 5.11.9)

The coefficient criterion also works for pointed bialgebras. The implication
in either direction is independent of the conjectures surrounding 5.11.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory Limits MonoidalCategory MatrixCoefficient finiteRational Module
open scoped Pointwise ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
local notation "C" => FiniteRightComodule k H

open Coalgebra
attribute [local instance] Abelian.hasFiniteBiproducts

/-- EGNO 5.11.9. The generating set is the same as in Conjecture 5.11.7. -/
theorem pointed_generation_iff (hp : IsPointedCoalgebra k H) :
    Algebra.adjoin k {x : H | IsGroupLikeElem k x ∨
      ∃ g h : GroupLike k H, IsSkewPrimitiveElem k g.val h.val x} = ⊤ ↔
    TensorGeneratedBy (fun X : C => ∃ s : ObjectCompositionSeries X, s.length = 2) := by
  rw [tensorGeneratedBy_iff_adjoin, letterSpace, iSup_length_two_coefficients_eq_firstSpan hp,
    TaftWilson.firstSpan, Algebra.adjoin_span]
  have hg : Set.range (fun g : GroupLike k H => g.val) = {x | IsGroupLikeElem k x} :=
    Set.ext fun x => ⟨by rintro ⟨g, rfl⟩; exact g.isGroupLikeElem_val,
      fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hg]
  rfl

end CatLib.FiniteRightComodule
