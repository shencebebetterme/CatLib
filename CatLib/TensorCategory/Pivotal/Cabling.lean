/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Twist

@[expose] public section
/-! # Cabling: a strand that winds several times through a loop -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The curl is the twist: for the pairing `(V', V)` obtained from `(V, V')` by the braiding
and an automorphism `t` of `V`, the partial trace of the braiding of `V` with itself is `t`. -/
theorem rightPartialTrace_braiding_self (V V' : C) [ExactPairing V V'] (t : V ≅ V) :
    @rightPartialTrace C _ _ V V' _ (twistedSwap V V' t) V V (β_ V V).hom = t.hom := by
  let _ := twistedSwap V V' t
  dsimp only [rightPartialTrace]
  rw [twistedSwap_evaluation]
  dsimp only [swapEvaluation]
  have ht : (β_ V V).hom ≫ V ◁ t.hom = t.hom ▷ V ≫ (β_ V V).hom := by
    simp
  have hhex : (β_ V V).hom ▷ V' ≫ (α_ V V V').hom ≫ V ◁ (β_ V V').hom =
      (α_ V V V').hom ≫ (β_ V (V ⊗ V')).hom ≫ (α_ V V' V).hom :=
    (BraidedCategory.hexagon_forward V V V').symm
  have hnat : V ◁ η_ V V' ≫ (β_ V (V ⊗ V')).hom = (β_ V (𝟙_ C)).hom ≫ η_ V V' ▷ V :=
    BraidedCategory.braiding_naturality_right V (η_ V V')
  have hzig := ExactPairing.evaluation_coevaluation V V'
  calc
    _ = 𝟙 _ ⊗≫ V ◁ η_ V V' ⊗≫ ((β_ V V).hom ≫ V ◁ t.hom) ▷ V' ⊗≫
          V ◁ (β_ V V').hom ⊗≫ V ◁ ε_ V V' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V V' ≫ t.hom ▷ (V ⊗ V')) ⊗≫
          ((β_ V V).hom ▷ V' ≫ (α_ V V V').hom ≫ V ◁ (β_ V V').hom) ⊗≫
          V ◁ ε_ V V' ⊗≫ 𝟙 _ := by
      rw [ht]; monoidal
    _ = t.hom ≫ (𝟙 _ ⊗≫ (V ◁ η_ V V' ≫ (β_ V (V ⊗ V')).hom) ⊗≫
          V ◁ ε_ V V' ⊗≫ 𝟙 _) := by
      rw [whisker_exchange, hhex]; monoidal
    _ = t.hom ≫ (𝟙 _ ⊗≫ (η_ V V' ▷ V ≫ (α_ V V' V).hom ≫ V ◁ ε_ V V') ⊗≫ 𝟙 _) := by
      rw [hnat, braiding_tensorUnit_right]; monoidal
    _ = _ := by
      rw [hzig]; monoidal

end Pivotal
