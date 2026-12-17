/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:20:32 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Monoidal

/-! # Symmetry of the partition category -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {t : k} {A B C D : Row t}

def crossing (A B : Row t) : A ⊗ B ≅ B ⊗ A :=
  relabelIso (X := join A B) (Y := join B A) (Equiv.sumComm A B)

theorem cross_hom (A B : Row t) : (crossing A B).hom =
    relabel (X := join A B) (Y := join B A) (Equiv.sumComm A B) := rfl

theorem cross_natural (f : A ⟶ B) (g : C ⟶ D) :
    (f ⊗ₘ g) ≫ (crossing B D).hom = (crossing A C).hom ≫ (g ⊗ₘ f) := by
  simp only [tensor_eq, cross_hom]
  induction f using hom_induction with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | smul _ _ i => simp [i]
  | basis P =>
    induction g using hom_induction with
    | zero => simp
    | add _ _ i j => simp [i,j]
    | smul _ _ i => simp [i]
    | basis Q =>
      rw [juxtapose_diagram, juxtapose_diagram]
      apply diagram_natural
      intro n x y
      erw [matrix_parallel, matrix_parallel]
      exact mul_comm _ _

theorem whisker_left (X : Row t) (g : A ⟶ B) : X ◁ g = juxtapose (𝟙 X) g := rfl
theorem whisker_right (f : A ⟶ B) (X : Row t) : f ▷ X = juxtapose f (𝟙 X) := rfl

instance : SymmetricCategory (Row t) where
  braiding := crossing
  braiding_naturality_right X _ _ f := cross_natural (𝟙 X) f
  braiding_naturality_left f Z := cross_natural f (𝟙 Z)
  hexagon_forward X Y Z := by
    simp only [whisker_left, whisker_right, assoc_hom, cross_hom, ← relabel_refl,
      juxtapose_relabel, relabel_comp]
    apply congrArg relabel
    ext i
    rcases i with ((x|y)|z) <;> rfl
  hexagon_reverse X Y Z := by
    simp only [whisker_left, whisker_right, assoc_inv, cross_hom, ← relabel_refl,
      juxtapose_relabel, relabel_comp]
    apply congrArg relabel
    ext i
    rcases i with (x|(y|z)) <;> rfl
  symmetry X Y := by
    rw [cross_hom, cross_hom, relabel_comp, ← relabel_refl]
    apply congrArg relabel
    ext i
    rcases i with (x|y) <;> rfl

end CatLib.PartitionDiagram
