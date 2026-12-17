/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:49:54 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PairingElements

/-! # Contracting a pure tensor against a cup and a cap

These calculations apply in any monoidal category. The order of the maps
in the second contraction reverses on passing through the pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory

variable {D : Type*} [Category* D] [MonoidalCategory D] {V W : D} (p : ExactPairing V W)

/-- The ordinary triangle with endomorphisms inserted at its two ends. -/
theorem contractCupCap (f g : V ⟶ V) :
    (p.coevaluation' ≫ g ▷ W) ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ (W ◁ f ≫ p.evaluation') =
      (λ_ V).hom ≫ f ≫ g ≫ (ρ_ V).inv := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange, whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, reassoc_of% p.evaluation_coevaluation', leftUnitor_naturality_assoc,
    rightUnitor_inv_naturality]

/-- The opposite triangle with endomorphisms inserted at its two ends. -/
theorem contractCapCup (f g : W ⟶ W) :
    W ◁ (p.coevaluation' ≫ V ◁ g) ≫ (α_ _ _ _).inv ≫ (f ▷ V ≫ p.evaluation') ▷ W =
      (ρ_ W).hom ≫ f ≫ g ≫ (λ_ W).inv := by
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, reassoc_of% p.coevaluation_evaluation', rightUnitor_naturality_assoc,
    leftUnitor_inv_naturality]

/-- The component of the first contraction on a pure tensor. -/
theorem contractFirst (a : V ⟶ V) (b : W ⟶ W) (c r s b' : V ⟶ V)
    (hb : W ◁ b' ≫ p.evaluation' = b ▷ V ≫ p.evaluation') :
    (p.coevaluation' ≫ s ▷ W) ▷ V ≫ (α_ _ _ _).hom ≫ (a ⊗ₘ b ⊗ₘ c) ≫
      V ◁ (W ◁ r ≫ p.evaluation') =
      (λ_ V).hom ≫ c ≫ r ≫ b' ≫ s ≫ a ≫ (ρ_ V).inv := by
  have hh : (b ⊗ₘ c) ≫ W ◁ r ≫ p.evaluation' = W ◁ (c ≫ r ≫ b') ≫ p.evaluation' := by
    rw [tensorHom_def', Category.assoc, ← whisker_exchange_assoc, ← hb,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
  rw [tensorHom_def' a, Category.assoc (V ◁ _), ← whisker_exchange, ← whiskerLeft_comp_assoc,
    hh, reassoc_of% contractCupCap p, ← rightUnitor_inv_naturality]
  simp only [Category.assoc]

/-- For the second triangle test against the cap. This avoids choosing
a basis on either of the two dual objects. -/
theorem contractSecond (a : W ⟶ W) (b : V ⟶ V) (c : W ⟶ W) (r s : V ⟶ V)
    (a' c' : V ⟶ V) (ha : W ◁ a' ≫ p.evaluation' = a ▷ V ≫ p.evaluation')
    (hc : W ◁ c' ≫ p.evaluation' = c ▷ V ≫ p.evaluation') :
    ((ρ_ W).inv ≫ W ◁ (p.coevaluation' ≫ s ▷ W) ≫ (a ⊗ₘ b ⊗ₘ c) ≫
      (α_ _ _ _).inv ≫ (W ◁ r ≫ p.evaluation') ▷ W ≫ (λ_ W).hom) ▷ V ≫ p.evaluation' =
      W ◁ (c' ≫ s ≫ b ≫ r ≫ a') ≫ p.evaluation' := by
  let : HasRightDual V := { rightDual := W, exact := p }
  have hm (u : V ⟶ V) : (uᘁ : W ⟶ W) ▷ V ≫ p.evaluation' = W ◁ u ≫ p.evaluation' :=
    rightAdjointMate_comp_evaluation u
  have hn (u : V ⟶ V) : p.coevaluation' ≫ V ◁ (uᘁ : W ⟶ W) = p.coevaluation' ≫ u ▷ W :=
    coevaluation_comp_rightAdjointMate u
  have cap : a ▷ V ≫ W ◁ r ≫ p.evaluation' = ((r ≫ a')ᘁ : W ⟶ W) ▷ V ≫ p.evaluation' := by
    rw [← whisker_exchange_assoc, ← ha, hm, whiskerLeft_comp, Category.assoc]
  have cup : (p.coevaluation' ≫ s ▷ W) ≫ (b ⊗ₘ c) =
      p.coevaluation' ≫ V ◁ ((c' ≫ s ≫ b)ᘁ : W ⟶ W) := by
    rw [hn, comp_whiskerRight, comp_whiskerRight, ← Category.assoc,
      ← coevaluation_of_evaluation p p c' c hc.symm, Category.assoc p.coevaluation' (V ◁ c),
      whisker_exchange_assoc,
      whisker_exchange, tensorHom_def]
    simp only [Category.assoc]
  rw [tensorHom_def' a, Category.assoc (W ◁ _), ← whiskerLeft_comp_assoc, cup,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, cap,
    reassoc_of% contractCapCup p, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    ← comp_rightAdjointMate, hm]
  simp only [Category.assoc]

end CatLib.FiberEnd
