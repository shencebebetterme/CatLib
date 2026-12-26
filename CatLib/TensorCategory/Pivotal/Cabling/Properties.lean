/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Pivotal.Cabling.
-/
module
public import CatLib.TensorCategory.Pivotal.Cabling
public import CatLib.TensorCategory.Pivotal.Twist.Properties

@[expose] public section
/-! # Cabling: a strand that winds several times through a loop -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If an endomorphism `s` of a dual `X'` of `X` and an automorphism `t` of `X` satisfy, under
the evaluation, `s` after the double braiding `= t⁻¹` and `s = t` (as the components of a ribbon
structure at `X'` and `X` do), then the evaluation preceded by the inverse braiding is the
evaluation preceded by the braiding and `t` twice. -/
theorem braiding_inv_comp_evaluation_of_twist (X X' : C) [ExactPairing X X'] (t : X ≅ X)
    (s : X' ⟶ X')
    (h1 : s ▷ X ≫ (CatLib.doubleBraiding X' X).hom ≫ ε_ X X' = X' ◁ t.inv ≫ ε_ X X')
    (h2 : s ▷ X ≫ ε_ X X' = X' ◁ t.hom ≫ ε_ X X') :
    (β_ X' X).inv ≫ ε_ X X' = t.hom ▷ X' ≫ t.hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
  dsimp only [CatLib.doubleBraiding, Iso.trans_hom] at h1
  have e1 : (β_ X' X).inv ≫ X' ◁ t.inv ≫ ε_ X X' = (β_ X X').hom ≫ s ▷ X ≫ ε_ X X' := by
    rw [← h1]
    simp
  have e2 : t.inv ▷ X' ≫ (β_ X' X).inv ≫ ε_ X X' = t.hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
    rw [braiding_naturality_left_assoc, ← h2, ← e1, braiding_inv_naturality_left_assoc]
  calc
    _ = (t.hom ≫ t.inv) ▷ X' ≫ (β_ X' X).inv ≫ ε_ X X' := by
      rw [Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    _ = _ := by
      rw [comp_whiskerRight, Category.assoc, e2]

/-- The curl on the left: for the pairing of `V'` with `V` twisted by an automorphism `t` of
`V`, the left partial trace of the braiding of `V` with itself is `t`, provided the evaluation
of `V` preceded by the inverse braiding is the evaluation preceded by the braiding and `t`
twice. -/
theorem leftPartialTrace_braiding_self (V V' : C) [ExactPairing V V'] (t : V ≅ V)
    (h : (β_ V' V).inv ≫ ε_ V V' = t.hom ▷ V' ≫ t.hom ▷ V' ≫ (β_ V V').hom ≫ ε_ V V') :
    @leftPartialTrace C _ _ V V' _ (twistedSwap V V' t) V V (β_ V V).hom = t.hom := by
  let _ := twistedSwap V V' t
  have hev : ε_ V' V = t.hom ▷ V' ≫ (β_ V V').hom ≫ ε_ V V' := twistedSwap_evaluation V V' t
  have h1 : (α_ V' V V).hom ≫ V' ◁ (β_ V V).hom ≫ (α_ V' V V).inv =
      (β_ (V' ⊗ V) V).hom ≫ (α_ V V' V).inv ≫ (β_ V' V).inv ▷ V := by
    rw [braiding_tensor_left_hom]; simp
  have h2 : η_ V' V ▷ V ≫ (β_ (V' ⊗ V) V).hom = (β_ (𝟙_ C) V).hom ≫ V ◁ η_ V' V :=
    braiding_naturality_left (η_ V' V) V
  have h3 : (β_ V' V).inv ▷ V ≫ ε_ V V' ▷ V = t.hom ▷ V' ▷ V ≫ ε_ V' V ▷ V := by
    rw [← comp_whiskerRight, h, ← hev, comp_whiskerRight]
  have hzig := ExactPairing.coevaluation_evaluation V' V
  dsimp only [leftPartialTrace]
  calc
    _ = (λ_ V).inv ≫ η_ V' V ▷ V ≫ ((α_ V' V V).hom ≫ V' ◁ (β_ V V).hom ≫ (α_ V' V V).inv) ≫
          ε_ V V' ▷ V ≫ (λ_ V).hom := by
      simp only [Category.assoc]
    _ = (λ_ V).inv ≫ (η_ V' V ▷ V ≫ (β_ (V' ⊗ V) V).hom) ≫ (α_ V V' V).inv ≫
          ((β_ V' V).inv ▷ V ≫ ε_ V V' ▷ V) ≫ (λ_ V).hom := by
      rw [h1]; simp only [Category.assoc]
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V' V ≫ t.hom ▷ (V' ⊗ V)) ⊗≫ ε_ V' V ▷ V ⊗≫ 𝟙 _ := by
      rw [h2, h3, braiding_tensorUnit_left]; monoidal
    _ = t.hom ≫ (𝟙 _ ⊗≫ (V ◁ η_ V' V ≫ (α_ V V' V).inv ≫ ε_ V' V ▷ V) ⊗≫ 𝟙 _) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [hzig]; monoidal

end Pivotal
