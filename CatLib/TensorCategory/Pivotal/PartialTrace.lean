/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:03:46 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PivotalTensor

/-! # Partial traces without a pivotal structure

Closing an input strand needs only a cup and a cap. A chosen isomorphism
of an object with its double dual supplies the opposite cup and cap for
that object. The two orders of closing a pair of strands agree.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section Planar
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Close the right tensor factor with a prescribed cup and cap. -/
def partialTraceRight {X Y E : C} (u : 𝟙_ C ⟶ Y ⊗ E) (v : Y ⊗ E ⟶ 𝟙_ C)
    (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  𝟙 X ⊗≫ X ◁ u ⊗≫ f ▷ E ⊗≫ X ◁ v ⊗≫ 𝟙 X

/-- Close the left tensor factor with a prescribed cup and cap. -/
def partialTraceLeft {X Y D : C} (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C)
    (f : X ⊗ Y ⟶ X ⊗ Y) : Y ⟶ Y :=
  𝟙 Y ⊗≫ u ▷ Y ⊗≫ D ◁ f ⊗≫ v ▷ Y ⊗≫ 𝟙 Y

theorem partialTrace_interchange {X Y D E : C} (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C)
    (a : 𝟙_ C ⟶ Y ⊗ E) (b : Y ⊗ E ⟶ 𝟙_ C) (f : X ⊗ Y ⟶ X ⊗ Y) :
    u ≫ D ◁ partialTraceRight a b f ≫ v = a ≫ partialTraceLeft u v f ▷ E ≫ b := by
  calc
    _ = 𝟙 (𝟙_ C) ⊗≫ (u ⊗ₘ a) ⊗≫ (D ◁ f) ▷ E ⊗≫ (v ⊗ₘ b) ⊗≫ 𝟙 (𝟙_ C) := by
      rw [tensorHom_def u a, tensorHom_def' v b]
      dsimp only [partialTraceRight]
      monoidal
    _ = _ := by
      rw [tensorHom_def' u a, tensorHom_def v b]
      dsimp only [partialTraceLeft]
      monoidal
end Planar

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

def bidualCap {X : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) : X ⊗ (Xᘁ : C) ⟶ 𝟙_ C :=
  x.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)

def bidualCup {X : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ (Xᘁ : C) ◁ x.inv

theorem leftQuantumTrace_eq_closure {X : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) (f : X ⟶ X) :
    (leftQuantumTrace (f ≫ x.hom)).asHom = η_ X (Xᘁ) ≫ f ▷ (Xᘁ : C) ≫ bidualCap x := by
  simp only [leftQuantumTrace, comp_whiskerRight, Category.assoc, bidualCap]

theorem dualQuantumTrace_eq_closure {X : C} (x : X ≅ ((Xᘁ : C)ᘁ : C)) (f : X ⟶ X) :
    (leftQuantumTrace (fᘁ ≫ x.invᘁ)).asHom = bidualCup x ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ) := by
  change η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ (fᘁ ≫ x.invᘁ) ▷ ((Xᘁ : C)ᘁ : C) ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation]
  simp only [bidualCup, Category.assoc]

end Rigid
end CatLib.FusionCenter
