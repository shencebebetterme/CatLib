/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:19:28 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Tensor

/-! # The symmetric monoidal partition category

The structural maps are graphs of bijections of the underlying finite sets.
Their naturality is the compatibility of the equality-pattern matrices
with regrouping, omitting an empty row, or exchanging the two rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {t : k} {A B C D E F : Row t}

theorem assoc_natural (f : A ⟶ B) (g : C ⟶ D) (h : E ⟶ F) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ B D F).hom = (α_ A C E).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  simp only [tensor_eq, assoc_hom]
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
      induction h using hom_induction with
      | zero => simp
      | add _ _ i j => simp [i,j]
      | smul _ _ i => simp [i]
      | basis S =>
        simp only [juxtapose_diagram]
        apply diagram_natural
        intro n x y
        erw [matrix_parallel, matrix_parallel, matrix_parallel, matrix_parallel]
        exact mul_assoc _ _ _

theorem left_natural (f : A ⟶ B) :
    (𝟙 (𝟙_ (Row t)) ⊗ₘ f) ≫ (λ_ B).hom = (λ_ A).hom ≫ f := by
  simp only [tensor_eq, left_hom]
  induction f using hom_induction with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | smul _ _ i => simp [i]
  | basis P =>
    rw [← relabel_refl]
    unfold relabel
    rw [juxtapose_diagram]
    apply diagram_natural
    intro n x y
    rw [matrix_parallel, matrix_graph, ite_eq_left (funext fun i => Empty.elim i), one_mul]
    rfl

theorem right_natural (f : A ⟶ B) :
    (f ⊗ₘ 𝟙 (𝟙_ (Row t))) ≫ (ρ_ B).hom = (ρ_ A).hom ≫ f := by
  simp only [tensor_eq, right_hom]
  induction f using hom_induction with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | smul _ _ i => simp [i]
  | basis P =>
    rw [← relabel_refl]
    unfold relabel
    rw [juxtapose_diagram]
    apply diagram_natural
    intro n x y
    rw [matrix_parallel, matrix_graph, ite_eq_left (funext fun i => Empty.elim i), mul_one]
    rfl

instance : MonoidalCategory (Row t) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun A B => by
    rw [tensor_eq, ← relabel_refl A, ← relabel_refl B, juxtapose_relabel, Equiv.sumCongr_refl]
    rfl)
  (id_tensorHom := by intros; rfl)
  (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := juxtapose_comp)
  (associator_naturality := assoc_natural)
  (leftUnitor_naturality := left_natural)
  (rightUnitor_naturality := right_natural)
  (pentagon := fun W X Y Z => by
    simp only [tensor_eq, assoc_hom, ← relabel_refl, juxtapose_relabel, relabel_comp]
    apply congrArg relabel
    ext i
    rcases i with (((w|x)|y)|z) <;> rfl)
  (triangle := fun X Y => by
    simp only [tensor_eq, assoc_hom, left_hom, right_hom, ← relabel_refl,
      juxtapose_relabel, relabel_comp]
    apply congrArg relabel
    ext i
    rcases i with ((x|e)|y)
    · rfl
    · exact Empty.elim e
    · rfl)

instance : MonoidalPreadditive (Row t) where
  whiskerLeft_zero := by intros; exact map_zero _
  zero_whiskerRight := by
    intro Z X Y
    change juxtapose (0 : X ⟶ Y) (𝟙 Z) = 0
    rw [map_zero, LinearMap.zero_apply]
  whiskerLeft_add _ _ := map_add _ _ _
  add_whiskerRight f g := LinearMap.congr_fun (map_add juxtapose f g) _

instance : MonoidalLinear k (Row t) where
  whiskerLeft_smul X _ _ r f := map_smul (juxtapose (𝟙 X)) r f
  smul_whiskerRight r _ _ f X := LinearMap.congr_fun (map_smul juxtapose r f) (𝟙 X)

end CatLib.PartitionDiagram
