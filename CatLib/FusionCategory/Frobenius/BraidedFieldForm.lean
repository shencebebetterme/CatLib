/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:03:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredBraid
public import CatLib.TensorCategory.Braided.Fusion

/-! # A number-field realization of a colored braid representation

The field is a parameter so that all words can use a single field.
The comparison intertwines the whole color-preserving group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory Limits

/-- A model of the multiplicity representation whose scalar extension
identifies with the given complex representation. -/
structure FieldForm (K : IntermediateField ℚ ℂ) {I : Type*} {C : Type 1}
    [Category.{0} C] [BraidedFusionCategory ℂ C] {n : ℕ}
    (w : Fin n → I) (A : I → C) [HasBiproduct A] (S : C) where
  V : Type
  [add : AddCommGroup V]
  [moduleK : Module K V]
  [finite : FiniteDimensional K V]
  ρ : Representation K (stabilizer w) V
  e : _root_.TensorProduct K ℂ V ≃ₗ[ℂ] (S ⟶ word A w)
  he : ∀ b x, e ((ρ b).baseChange ℂ x) = multiplicityAction w ℂ A S b (e x)

attribute [instance] FieldForm.add FieldForm.moduleK FieldForm.finite

end CatLib.Frobenius.ColoredBraid
