/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:30:51 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # Moving the ribbon twist across an arbitrary exact pairing -/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A balancing is ribbon if its two components can slide across every evaluation. -/
theorem BraidingTwist.isRibbon_of_evaluation (t : BraidingTwist C)
    (h : ∀ X : C, (Xᘁ : C) ◁ t.θ.hom.app X ≫ ε_ X (Xᘁ) =
      t.θ.hom.app (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ)) : t.IsRibbon := by
  intro X
  have eq := congrArg (tensorRightHomEquiv (Xᘁ : C) X (Xᘁ : C) (𝟙_ C)) (h X)
  simpa using eq

/-- A ribbon twist slides across any form `v : Y ⊗ X ⟶ 𝟙`. Transposing
`v` gives a map `Y ⟶ Xᘁ` to which naturality of the twist applies. -/
theorem RibbonStructure.twist_form {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (r : RibbonStructure C) {Y X : C}
    (v : Y ⊗ X ⟶ 𝟙_ C) :
    Y ◁ r.θ.hom.app X ≫ v = r.θ.hom.app Y ▷ X ≫ v := by
  let g := tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C) v ≫ (λ_ _).hom
  have fac : g ▷ X ≫ ε_ X (Xᘁ) = v := by
    apply (tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C)).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
    simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have slide : (Xᘁ : C) ◁ r.θ.hom.app X ≫ ε_ X (Xᘁ : C) =
      r.θ.hom.app (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) := by
    let t : X ⟶ X := r.θ.hom.app X
    have h : tᘁ = r.θ.hom.app (Xᘁ : C) := r.ribbon X
    rw [← h]
    exact (rightAdjointMate_comp_evaluation t).symm
  erw [← fac, whisker_exchange_assoc g (r.θ.hom.app X), slide,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congrArg (fun u : Y ⟶ Xᘁ => u ▷ X ≫ ε_ X (Xᘁ)) (r.θ.hom.naturality g)

/-- The twist can be moved from either leg of an evaluation to the other,
including when the supplied dual differs from the chosen right dual. -/
theorem RibbonStructure.twist_evaluation (r : RibbonStructure C) {X Y : C} (p : ExactPairing X Y) :
    Y ◁ r.θ.hom.app X ≫ p.evaluation' = r.θ.hom.app Y ▷ X ≫ p.evaluation' :=
  r.twist_form p.evaluation'

end CatLib
