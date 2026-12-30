/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:23:27 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Structure
public import CatLib.TensorCategory.QuantumTraceLaws

/-! # Tracing a crossing in a braided category

Closing the right strand of the self-braiding with the Drinfeld cap
gives the identity. In particular a line with trivial self-braiding
has Drinfeld trace one without choosing a pivotal or ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The partial trace identity for a single exact pairing. -/
theorem drinfeld_trace_crossing (X Y : C) [ExactPairing X Y] :
    X ◁ η_ X Y ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫
      (α_ X X Y).hom ≫ X ◁ ((β_ X Y).hom ≫ ε_ X Y) ≫ (ρ_ X).hom = (ρ_ X).hom := by
  have hex := braiding_tensor_right_hom_assoc X X Y ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom)
  simp only [Iso.inv_hom_id_assoc] at hex
  rw [whiskerLeft_comp, Category.assoc (X ◁ (β_ X Y).hom), ← hex,
    braiding_naturality_right_assoc, braiding_tensorUnit_right, ExactPairing.evaluation_coevaluation_assoc]
  simp

variable [RightRigidCategory C]

/-- This needs only faithfulness of tensoring by the object, satisfied
in particular by an invertible object. -/
theorem drinfeld_trace_of_self (X : C) [(tensorLeft X).Faithful]
    (self : (β_ X X).hom = 𝟙 _) :
    leftQuantumTrace (drinfeldIso X).hom = 1 := by
  have t := drinfeld_trace_crossing X (Xᘁ : C)
  rw [self, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← Category.assoc] at t
  have u := (cancel_mono (ρ_ X).hom).mp (t.trans (Category.id_comp _).symm)
  apply End.ext
  apply (tensorLeft X).map_injective
  change X ◁ (η_ X (Xᘁ) ≫ (drinfeldIso X).hom ▷ _ ≫ ε_ _ _) = X ◁ 𝟙 _
  rw [drinfeldIso_evaluation, whiskerLeft_comp, whiskerLeft_id, u]

/-- The Drinfeld trace depends only on the isomorphism class. -/
theorem drinfeld_trace_iso {X Y : C} (e : X ≅ Y) :
    leftQuantumTrace (drinfeldIso X).hom = leftQuantumTrace (drinfeldIso Y).hom := by
  rw [← Category.id_comp (drinfeldIso X).hom, ← e.hom_inv_id,
    Category.assoc, leftQuantumTrace_cyclic, Category.assoc, ← drinfeldIso_natural,
    ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- Additivity under a finite resolution of the identity by split
inclusions. No biproduct choice is required. -/
theorem drinfeld_trace_sum [Preadditive C] [MonoidalPreadditive C]
    {I : Type*} [Fintype I] {V : I → C} {A : C}
    (j : ∀ i, V i ⟶ A) (p : ∀ i, A ⟶ V i)
    (split : ∀ i, j i ≫ p i = 𝟙 _) (total : ∑ i, p i ≫ j i = 𝟙 A) :
    leftQuantumTrace (drinfeldIso A).hom =
      ∑ i, leftQuantumTrace (drinfeldIso (V i)).hom := by
  calc
    _ = leftQuantumTrace (∑ i, (p i ≫ j i) ≫ (drinfeldIso A).hom) := by
      rw [← Preadditive.sum_comp, total, Category.id_comp]
    _ = _ := by
      rw [leftQuantumTrace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc,
        ← drinfeldIso_natural, ← Category.assoc, split, Category.id_comp]

end CatLib.FusionCenter
