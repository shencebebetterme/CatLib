/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Basic
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Quantum trace cyclicity and duals of direct sums -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib
open scoped Classical

namespace CatLib.FusionCenter

section Trace

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Closing the composite with the duality pairing allows the first map to pass
around the trace, where it becomes its double dual. -/
theorem leftQuantumTrace_cyclic {X Y : C} (f : X ⟶ Y) (a : Y ⟶ (doubleDual C).obj X) :
    leftQuantumTrace (f ≫ a) = leftQuantumTrace (a ≫ (doubleDual C).map f) := by
  apply End.ext
  change η_ X (Xᘁ) ≫ (f ≫ a) ▷ Xᘁ ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) =
    η_ Y (Yᘁ) ≫ (a ≫ (fᘁ)ᘁ) ▷ Yᘁ ≫ ε_ (Yᘁ) ((Yᘁ)ᘁ)
  simp only [comp_whiskerRight, Category.assoc]
  rw [← coevaluation_comp_rightAdjointMate_assoc, whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation]
  rfl

/-- Pivotal dimension depends only on an object's isomorphism class. -/
theorem pivotalDimension_iso (p : PivotalStructure C) {X Y : C} (e : X ≅ Y) :
    p.dim X = p.dim Y := by
  change leftQuantumTrace (p.iso.hom.app X) = leftQuantumTrace (p.iso.hom.app Y)
  have he : p.iso.hom.app X = e.hom ≫ e.inv ≫ p.iso.hom.app X := by simp
  calc
    _ = leftQuantumTrace (e.hom ≫ e.inv ≫ p.iso.hom.app X) := congrArg _ he
    _ = leftQuantumTrace ((e.inv ≫ p.iso.hom.app X) ≫ (doubleDual C).map e.hom) :=
      leftQuantumTrace_cyclic _ _
    _ = _ := by rw [Category.assoc, ← p.iso.hom.naturality e.hom]; simp

end Trace

section Additive

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RightRigidCategory C]

theorem rightMate_sum {I : Type*} [Fintype I] {X Y : C} (f : I → (X ⟶ Y)) :
    rightAdjointMate (∑ j, f j) = ∑ j, rightAdjointMate (f j) := by
  simp [rightAdjointMate, sum_whiskerRight,
    whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

/-- Reversing the biproduct projections and inclusions exhibits the dual of a finite
direct sum as a direct sum of the dual objects. -/
def rightDualBiproductIso {I : Type*} [Fintype I] (V : I → C)
    [HasBiproduct V] [HasBiproduct (fun j => (V j)ᘁ)] :
    (⨁ V)ᘁ ≅ ⨁ (fun j => (V j)ᘁ) := by
  classical
  let b : Bicone (fun j => (V j)ᘁ) := {
    pt := (⨁ V)ᘁ
    π := fun j => (biproduct.ι V j)ᘁ
    ι := fun j => (biproduct.π V j)ᘁ
    ι_π := fun i j => by
      rw [← comp_rightAdjointMate]
      by_cases e : i = j
      · subst j; simp [rightAdjointMate_id]
      · simp [e, Ne.symm e, rightAdjointMate] }
  apply biproduct.uniqueUpToIso _ (b := b)
  apply isBilimitOfTotal
  change (∑ j, (biproduct.ι V j)ᘁ ≫ (biproduct.π V j)ᘁ) = _
  simp_rw [← comp_rightAdjointMate, ← rightMate_sum]
  rw [biproduct.total, rightAdjointMate_id]

end Additive

end CatLib.FusionCenter
