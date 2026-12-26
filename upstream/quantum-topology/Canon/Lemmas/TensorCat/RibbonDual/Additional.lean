/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.RibbonDual.
-/
module
/-
Consequences of the ribbon axiom: the trace of a ribbon structure is invariant under taking
duals.
-/
public import Canon.Lemmas.Pivotal.BraidedMate.Additional
public import Canon.Lemmas.Pivotal.Ribbon.Additional
public import Canon.Lemmas.TensorCat.RibbonDual

@[expose] public section
/-! # The trace of a ribbon structure and duals -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure, an endomorphism and its dual have the same trace. -/
theorem ribbonTrace_rightAdjointMate (h : IsRibbon θ) {X : C} (f : X ⟶ X) :
    ribbonTrace θ (rightAdjointMate f) = ribbonTrace θ f :=
  ribbonTrace_rightMate h X (Xᘁ : C) f

/-- For a ribbon structure, the S-matrix entry of right duals `Y'`, `X'` of `Y`, `X` is the
entry of `X`, `Y`: `s_{Y', X'} = s_{X, Y}`. -/
theorem sPairing_of_exactPairing (h : IsRibbon θ) (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] : sPairing θ Y' X' = sPairing θ X Y := by
  have hm := Pivotal.rightMate_monodromy X X' Y Y'
  have := ribbonTrace_rightMate h (X ⊗ Y) (Y' ⊗ X') (Pivotal.monodromy X Y)
  rw [hm] at this
  exact this

end TensorCat
