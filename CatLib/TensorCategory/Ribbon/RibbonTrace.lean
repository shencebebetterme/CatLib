/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import CatLib.TensorCategory.Ribbon.Basic

/-! # Computing the ribbon trace with an explicit dual

Closing a morphism uses one coevaluation, one twist, one crossing and one
evaluation. The comparison between two right duals intertwines their cups and
caps, so we can compute a ribbon trace using any explicit exact pairing.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

variable [BraidedCategory C] [RigidCategory C]

/-- A trace expressed with a single dual, after cancelling the dual comparison
built into the Drinfeld isomorphism. -/
theorem RibbonStructure.trace_eq_closure (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    (r.trace f).asHom = η_ X (Xᘁ) ≫ (f ≫ r.θ.hom.app X) ▷ (Xᘁ : C) ≫
      (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ) := by
  have evaluation := rightDualIso_evaluation (BraidedCategory.exactPairing_swap X (Xᘁ : C))
    (inferInstance : ExactPairing (Xᘁ : C) ((Xᘁ : C)ᘁ : C))
  change (drinfeldIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) _ = (β_ X (Xᘁ : C)).hom ≫ ε_ X _ at evaluation
  change η_ X (Xᘁ) ≫ (f ≫ r.θ.hom.app X ≫ (drinfeldIso X).hom) ▷ (Xᘁ : C) ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, evaluation]

/-- Compute a ribbon trace with any explicit exact pairing, independently of
which dual the rigid-category instance chose. -/
theorem RibbonStructure.trace_eq_closure_of_pairing (r : RibbonStructure C)
    {X Y : C} (p : ExactPairing X Y) (f : X ⟶ X) :
    (r.trace f).asHom = p.coevaluation' ≫ (f ≫ r.θ.hom.app X) ▷ Y ≫
      (β_ X Y).hom ≫ p.evaluation' := by
  let q : ExactPairing X (Xᘁ : C) := inferInstance
  let e := rightDualIso p q
  have cup : p.coevaluation' ≫ X ◁ e.hom = η_ X (Xᘁ : C) := rightDualIso_coevaluation p q
  have cap : e.hom ▷ X ≫ ε_ X (Xᘁ : C) = p.evaluation' := rightDualIso_evaluation p q
  rw [r.trace_eq_closure, ← cup, Category.assoc, whisker_exchange_assoc]
  change _ ≫ _ ≫ X ◁ e.hom ≫ (β_ X (Xᘁ : C)).hom ≫ _ = _
  rw [BraidedCategory.braiding_naturality_right_assoc X e.hom, cap]

open CategoryTheory.BraidedCategory

/-- Turning over a closed ribbon preserves its trace, even without finiteness or linearity. -/
theorem RibbonStructure.trace_mate (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    r.trace (rightAdjointMate f) = r.trace f := by
  apply End.ext
  rw [r.trace_eq_closure_of_pairing (exactPairing_swap X (Xᘁ : C)),
    r.trace_eq_closure f]
  let a (Y : C) : Y ⟶ Y := r.θ.hom.app Y
  change (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫ (fᘁ ≫ a (Xᘁ : C)) ▷ X ≫
    (β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) = _
  rw [Category.assoc, braiding_naturality_left_assoc, Iso.inv_hom_id_assoc]
  have nat : a X ≫ f = f ≫ a X := (r.θ.hom.naturality f).symm
  rw [show a (Xᘁ : C) = (a X)ᘁ from (r.ribbon X).symm, ← comp_rightAdjointMate,
    coevaluation_comp_rightAdjointMate_assoc, nat]

end CatLib

/-! ## Cyclicity and linearity -/

open CategoryTheory.BraidedCategory

namespace CatLib.RibbonStructure
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
variable (r : RibbonStructure C)

/-- Sliding a morphism around a closed ribbon preserves its trace. -/
theorem trace_cyclic {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    r.trace (f ≫ g) = r.trace (g ≫ f) := by
  apply End.ext
  rw [trace_eq_closure, trace_eq_closure]
  simp only [Category.assoc]
  rw [comp_whiskerRight, Category.assoc, ← coevaluation_comp_rightAdjointMate_assoc f]
  rw [whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [braiding_naturality_right_assoc, rightAdjointMate_comp_evaluation]
  rw [← braiding_naturality_left_assoc, ← Category.assoc ((g ≫ _) ▷ _), ← comp_whiskerRight]
  have natural : r.θ.hom.app X ≫ f = f ≫ r.θ.hom.app Y := (r.θ.hom.naturality f).symm
  rw [Category.assoc g, natural]

/-- Changing the chosen representative of an endomorphism preserves the trace. -/
theorem trace_conjugate {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    r.trace (e.inv ≫ f ≫ e.hom) = r.trace f := by
  rw [trace_cyclic, Category.assoc, e.hom_inv_id, Category.comp_id]

section Linear
variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Closing an endomorphism is linear. In particular, the trace of a sum over
fusion channels can be computed one summand at a time. -/
def traceLinear (X : C) : (X ⟶ X) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun f := (r.trace f).asHom
  map_add' f g := by simp [trace_eq_closure, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a f := by simp [trace_eq_closure, Linear.smul_comp, Linear.comp_smul]

end Linear
end CatLib.RibbonStructure
