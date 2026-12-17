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
namespace CatLib.RibbonStructure
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- The twist can be moved from either leg of an evaluation to the other,
including when the supplied dual differs from the chosen right dual. -/
theorem twist_evaluation (r : RibbonStructure C) {X Y : C} (p : ExactPairing X Y) :
    Y ◁ r.θ.hom.app X ≫ p.evaluation' = r.θ.hom.app Y ▷ X ≫ p.evaluation' := by
  let q : ExactPairing X (Xᘁ : C) := inferInstance
  let e := rightDualIso p q
  have cap : e.hom ▷ X ≫ ε_ X (Xᘁ : C) = p.evaluation' := rightDualIso_evaluation p q
  let t (Z : C) : Z ⟶ Z := r.θ.hom.app Z
  have dual : (t X)ᘁ = t (Xᘁ : C) := r.ribbon X
  have slide : (Xᘁ : C) ◁ t X ≫ ε_ X (Xᘁ : C) =
      t (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) := by
    rw [← dual]
    exact (rightAdjointMate_comp_evaluation (t X)).symm
  change Y ◁ t X ≫ _ = t Y ▷ X ≫ _
  rw [← cap, whisker_exchange_assoc e.hom (t X), slide,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congrArg (fun f : Y ⟶ Xᘁ => f ▷ X ≫ ε_ X (Xᘁ : C)) (r.θ.hom.naturality e.hom)

end CatLib.RibbonStructure
