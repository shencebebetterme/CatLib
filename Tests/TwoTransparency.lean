/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:18:05 +08:00
-/
import CatLib.TwoCategory.Center.Monodromy
import CatLib.TwoCategory.Center.Characters
import Mathlib.Data.ZMod.Basic

open CategoryTheory CatLib.TwoCategory CatLib.TwoCategory.HigherCenter

namespace TestProbes

noncomputable section

abbrev A := Multiplicative (ZMod 2)
def a : A := Multiplicative.ofAdd 1
def X := testObject (Additive ℂˣ) a

/-- Every individual double crossing contracts. -/
theorem pointwise (Y : Z₁ A (Additive ℂˣ)) : Centralizes X Y := by
  apply (centralizes_iff X Y).mpr
  intro b
  change (0 - 0) + (Y.cell () () () b a - Y.cell () () () a b) = 0
  have h : ∀ b : A, b = 1 ∨ b = a := by decide
  rcases h b with rfl | rfl
  · rw [Y.left, Y.right]
    simp
  · simp

/-- No natural multiplicative family of contractions exists. -/
theorem incoherent :
    IsEmpty (Gray.Transparency (braiding (G := A) (K := Additive ℂˣ)) X) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨e⟩ := (complex_transparent_iff X).mp ⟨s⟩
  have h : (1 : ZMod 2) = 0 := congrArg (fun z => z.val.toAdd) e.hom.point
  exact one_ne_zero h

example : Nonempty (Gray.Transparency
    (braiding (G := A) (K := Additive ℂˣ)) (complexUnit A)) :=
  (complex_transparent_iff _).mpr ⟨Bicategory.Equivalence.id _⟩

#print axioms pointwise
#print axioms incoherent

end
end TestProbes

#print axioms Gray.Syllepsis.transparent
#print axioms split_value
#print axioms transparency_natural
#print axioms transparency_tensor
#print axioms transparentOfGauge
#print axioms gaugeOfTransparent
#print axioms transparent_iff_equivalent_unit
#print axioms particleEquiv
#print axioms doubleSlide_eq_framedS
#print axioms complex_separates
#print axioms complex_transparent_iff
