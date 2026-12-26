/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Center.Induction.
-/
module
/-
Induction to the Drinfeld centre: the left adjoint of the forgetful functor on objects.
-/
public import CatLib.TensorCategory.Center.Averaging.Induction

@[expose] public section
/-! # Induction to the Drinfeld centre -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Center

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

section Adjunction

variable {V} {T : C} (b : HalfBraiding T)

omit [Fintype ι] [HasBiproduct (summand X X' V)] in
/-- The components `adjComp` are additive in the morphism. -/
theorem adjComp_add (Φ₁ Φ₂ : V ⟶ T) (Z Z' : C) [ExactPairing Z Z'] :
    adjComp b (Φ₁ + Φ₂) Z Z' = adjComp b Φ₁ Z Z' + adjComp b Φ₂ Z Z' := by
  simp [adjComp]

/-- `adjHom` is additive. -/
theorem adjHom_add (Φ₁ Φ₂ : V ⟶ T) :
    adjHom (X := X) X' V b (Φ₁ + Φ₂) = adjHom X' V b Φ₁ + adjHom X' V b Φ₂ := by
  rw [adjHom, adjHom, adjHom, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjComp_add, Preadditive.comp_add]

end Adjunction

end Center

end CenterInduction
