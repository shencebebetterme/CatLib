/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:06:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.CountingMatrices

/-! # Graphs and converse graphs of functions as counting matrices -/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Colors
variable {W X Y Z : Colors}

def push (f : X → Y) : X ⟶ Y := fun x y => if f x = y then 1 else 0
def pull (f : X → Y) : Y ⟶ X := fun y x => if f x = y then 1 else 0

theorem push_comp (f : X → Y) (g : Y ⟶ Z) (x : X) (z : Z) :
    (push f ≫ g) x z = g (f x) z := by simp [comp_apply,push]

theorem comp_pull (f : X ⟶ Y) (g : Z → Y) (x : X) (z : Z) :
    (f ≫ pull g) x z = f x (g z) := by simp [comp_apply,pull]

theorem push_push (f : X → Y) (g : Y → Z) :
    push f ≫ push g = push (g ∘ f) := by funext x z; rw [push_comp]; rfl

theorem pull_pull (f : X → Y) (g : Y → Z) :
    pull g ≫ pull f = pull (g ∘ f) := by funext x z; rw [comp_pull]; rfl

theorem push_id (X : Colors) : push (X := X) (Y := X) id = 𝟙 X := rfl
theorem pull_id (X : Colors) : pull (X := X) (Y := X) id = 𝟙 X := by
  funext i j
  rw [← push_id]
  simp [push,pull,eq_comm]

theorem perm_pull (e : X ≃ Y) : perm e = pull (X := Y) (Y := X) e.symm := by
  funext i j
  obtain ⟨x,rfl⟩ := e.surjective j
  simp [perm,pull,eq_comm]

theorem tensor_push (f : W → X) (g : Y → Z) :
    push f ⊗ₘ push g = push (X := W ⊗ Y) (Y := X ⊗ Z) (Prod.map f g) := by
  funext a b
  rw [tensor_apply]
  have eq : Prod.map f g a = b ↔ f a.1 = b.1 ∧ g a.2 = b.2 := Prod.ext_iff
  simp only [push]
  split_ifs <;> first | rfl | simp_all

theorem tensor_pull (f : W → X) (g : Y → Z) :
    pull f ⊗ₘ pull g = pull (X := W ⊗ Y) (Y := X ⊗ Z) (Prod.map f g) := by
  funext a b
  exact congrFun (congrFun (tensor_push f g) b) a

theorem push_right (f : X → Y) (Z : Colors) :
    push f ▷ Z = push (X := X ⊗ Z) (Y := Y ⊗ Z) (Prod.map f id) :=
  tensor_push f (show Z → Z from id)

theorem push_left (Z : Colors) (f : X → Y) :
    Z ◁ push f = push (X := Z ⊗ X) (Y := Z ⊗ Y) (Prod.map id f) :=
  tensor_push (show Z → Z from id) f

theorem pull_right (f : X → Y) (Z : Colors) :
    pull f ▷ Z = pull (X := X ⊗ Z) (Y := Y ⊗ Z) (Prod.map f id) := by
  rw [← tensorHom_id, ← pull_id Z]
  exact tensor_pull f (show Z → Z from id)

theorem pull_left (Z : Colors) (f : X → Y) :
    Z ◁ pull f = pull (X := Z ⊗ X) (Y := Z ⊗ Y) (Prod.map id f) := by
  rw [← id_tensorHom, ← pull_id Z]
  exact tensor_pull (show Z → Z from id) f

end Colors
end CatLib.StringDiagram
