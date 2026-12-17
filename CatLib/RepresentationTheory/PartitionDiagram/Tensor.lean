/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:18:30 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Relabeling
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Tensor product of rows and linear combinations of diagrams -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {t : k} {A B C D E F : Row t}

/-- Juxtapose the two finite sets of tensor factors. -/
def join (X Y : Row t) : Row t := ⟨X ⊕ Y⟩

/-- The empty row. -/
def empty (t : k) : Row t := ⟨Empty⟩

/-- The bilinear extension of juxtaposition. -/
def juxtapose : (A ⟶ B) →ₗ[k] (C ⟶ D) →ₗ[k] (join A C ⟶ join B D) :=
  Finsupp.linearCombination k fun P => Finsupp.linearCombination k fun Q =>
    diagram (X := join A C) (Y := join B D) (parallel P Q)

theorem juxtapose_diagram (P : Setoid (A ⊕ B)) (Q : Setoid (C ⊕ D)) :
    juxtapose (diagram P) (diagram Q) =
      diagram (X := join A C) (Y := join B D) (parallel P Q) := by
  unfold juxtapose diagram
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

theorem juxtapose_relabel (e : A ≃ B) (f : C ≃ D) :
    juxtapose (relabel e) (relabel f) =
      relabel (X := join A C) (Y := join B D) (e.sumCongr f) := by
  rw [relabel, relabel, juxtapose_diagram, parallel_graph]
  rfl

theorem juxtapose_comp (f : A ⟶ B) (g : C ⟶ D) (p : B ⟶ E) (q : D ⟶ F) :
    juxtapose f g ≫ juxtapose p q = juxtapose (f ≫ p) (g ≫ q) := by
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
      induction p using hom_induction with
      | zero => simp
      | add _ _ i j => simp [i,j]
      | smul _ _ i => simp [i]
      | basis S =>
        induction q using hom_induction with
        | zero => simp
        | add _ _ i j => simp [i,j]
        | smul _ _ i => simp [i]
        | basis T =>
          obtain ⟨l,c⟩ := parallel_comp P Q S T
          rw [juxtapose_diagram, juxtapose_diagram, diagram_comp, diagram_comp, diagram_comp]
          simp only [l,c,map_smul, LinearMap.smul_apply, juxtapose_diagram, smul_smul, pow_add]
          rw [mul_comm]

instance : MonoidalCategoryStruct (Row t) where
  tensorObj := join
  tensorHom := fun f g => juxtapose f g
  whiskerLeft A _ _ f := juxtapose (𝟙 A) f
  whiskerRight f B := juxtapose f (𝟙 B)
  tensorUnit := empty t
  associator X Y Z := relabelIso (Equiv.sumAssoc X Y Z)
  leftUnitor X := relabelIso (Equiv.emptySum Empty X)
  rightUnitor X := relabelIso (Equiv.sumEmpty X Empty)

theorem tensor_eq (f : A ⟶ B) (g : C ⟶ D) : f ⊗ₘ g = juxtapose f g := rfl

theorem assoc_hom (A B C : Row t) : (α_ A B C).hom =
    relabel (X := join (join A B) C) (Y := join A (join B C)) (Equiv.sumAssoc A B C) := rfl

theorem assoc_inv (A B C : Row t) : (α_ A B C).inv =
    relabel (X := join A (join B C)) (Y := join (join A B) C) (Equiv.sumAssoc A B C).symm := rfl

theorem left_hom (A : Row t) : (λ_ A).hom =
    relabel (X := join (empty t) A) (Y := A) (Equiv.emptySum Empty A) := rfl

theorem right_hom (A : Row t) : (ρ_ A).hom =
    relabel (X := join A (empty t)) (Y := A) (Equiv.sumEmpty A Empty) := rfl

end CatLib.PartitionDiagram
