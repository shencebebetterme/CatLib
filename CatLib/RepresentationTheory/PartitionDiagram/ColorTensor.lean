/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:29:06 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Specialization
public import CatLib.RepresentationTheory.PartitionDiagram.Symmetry
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The tensor comparison for two sets of colors -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical Matrix
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] (n : ℕ) {A B C D : Type}

/-- Functions on the colorings of a disjoint union separate as a tensor
product of functions on the two sets of colorings. -/
def combine (A B : Type) [Fintype B] :
    ((A → Fin n) → k) ⊗[k] ((B → Fin n) → k) ≃ₗ[k] ((A ⊕ B) → Fin n) → k :=
  (TensorProduct.piScalarRight k k ((A → Fin n) → k) (B → Fin n)).trans {
    toFun f x := f (x ∘ Sum.inr) (x ∘ Sum.inl)
    invFun f y x := f (Sum.elim x y)
    left_inv f := rfl
    right_inv f := by
      funext x
      exact congrArg f (show Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x by
        funext i; cases i <;> rfl)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem combine_tmul [Fintype B] (v : (A → Fin n) → k) (w : (B → Fin n) → k)
    (x : A ⊕ B → Fin n) :
    combine k n A B (v ⊗ₜ[k] w) x = v (x ∘ Sum.inl) * w (x ∘ Sum.inr) :=
  mul_comm _ _

/-- The comparison commutes with the permutation action because restriction
to each row commutes with renaming colors. -/
def combineIso (X Y : Row (n:k)) :
    (specialize k n).obj X ⊗ (specialize k n).obj Y ≅ (specialize k n).obj (X ⊗ Y) := by
  refine Action.mkIso (combine k n X Y).toFGModuleCatIso ?_
  intro σ
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v w
  rfl

def emptyEquiv : k ≃ₗ[k] ((Empty → Fin n) → k) where
  toFun a _ := a
  invFun f := f Empty.elim
  left_inv _ := rfl
  right_inv f := funext fun _ => congrArg f (Subsingleton.elim _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def emptyIso : 𝟙_ _ ≅ (specialize k n).obj (𝟙_ _) := by
  refine Action.mkIso (emptyEquiv k n).toFGModuleCatIso ?_
  intro σ
  rfl

theorem evaluate_parallel {A B C D : Row (n:k)} (f : A ⟶ B) (g : C ⟶ D)
    (x : A ⊕ C → Fin n) (y : B ⊕ D → Fin n) :
    evaluate k n (A := (join A C).carrier) (B := (join B D).carrier) (juxtapose f g) x y =
      evaluate k n f (x ∘ Sum.inl) (y ∘ Sum.inl) *
      evaluate k n g (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  induction f using hom_induction with
  | zero => simp
  | add _ _ i j => simp [i,j,add_mul]
  | smul _ _ i => simp [i,mul_assoc]
  | basis P =>
    induction g using hom_induction with
    | zero => simp
    | add _ _ i j => simp [i,j,mul_add]
    | smul _ _ i => simp [i,mul_left_comm]
    | basis Q =>
      rw [juxtapose_diagram]
      unfold diagram
      erw [evaluate_single, evaluate_single, evaluate_single, one_smul, one_smul, one_smul]
      exact matrix_parallel _ _ _ _

end CatLib.PartitionDiagram
