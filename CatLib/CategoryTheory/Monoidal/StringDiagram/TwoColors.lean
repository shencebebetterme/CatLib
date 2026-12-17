/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:07:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Graphs
public import CatLib.CategoryTheory.Monoidal.StringDiagram.IntegerTest

/-! # The two-color separable Frobenius functor -/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Functor.LaxMonoidal Functor.OplaxMonoidal
namespace Colors

def two : Colors := ⟨Bool⟩
def diag : two → (two ⊗ two).carrier := fun i => (i,i)
def collapse : two → (𝟙_ Colors).carrier := fun _ => ()

def paint : Counter ⥤ Colors where
  obj _ := two
  map _ := 𝟙 two
  map_comp _ _ := (Category.id_comp _).symm

@[simp] theorem paint_map {A B : Counter} (f : A ⟶ B) : paint.map f = 𝟙 two := rfl

instance : paint.LaxMonoidal where
  ε := pull collapse
  μ _ _ := pull diag
  μ_natural_left := by intros; change 𝟙 two ▷ two ≫ _ = _ ≫ 𝟙 two; simp
  μ_natural_right := by intros; change two ◁ 𝟙 two ≫ _ = _ ≫ 𝟙 two; simp
  associativity _ _ _ := by
    change pull diag ▷ two ≫ pull diag ≫ 𝟙 two = (α_ two two two).hom ≫ two ◁ pull diag ≫ pull diag
    rw [Category.comp_id,pull_right,pull_left,pull_pull,pull_pull]
    rw [show (α_ two two two).hom = perm (X := (two ⊗ two) ⊗ two) (Y := two ⊗ two ⊗ two)
        (Equiv.prodAssoc two two two) from rfl,
      perm_pull,pull_pull]
    rfl
  left_unitality _ := by
    change (λ_ two).hom = pull collapse ▷ two ≫ pull diag ≫ 𝟙 two
    rw [Category.comp_id,pull_right,pull_pull]
    exact perm_pull (X := 𝟙_ Colors ⊗ two) (Y := two) (Equiv.punitProd two)
  right_unitality _ := by
    change (ρ_ two).hom = two ◁ pull collapse ≫ pull diag ≫ 𝟙 two
    rw [Category.comp_id,pull_left,pull_pull]
    exact perm_pull (X := two ⊗ 𝟙_ Colors) (Y := two) (Equiv.prodPUnit two)

instance : paint.OplaxMonoidal where
  η := push collapse
  δ _ _ := push diag
  δ_natural_left := by intros; change _ ≫ 𝟙 two ▷ two = 𝟙 two ≫ _; simp
  δ_natural_right := by intros; change _ ≫ two ◁ 𝟙 two = 𝟙 two ≫ _; simp
  oplax_associativity _ _ _ := by
    change push diag ≫ push diag ▷ two ≫ (α_ two two two).hom =
      𝟙 two ≫ push diag ≫ two ◁ push diag
    rw [Category.id_comp,push_right,push_left,push_push]
    erw [push_push,push_push]
    rfl
  oplax_left_unitality _ := by
    change (λ_ two).inv = 𝟙 two ≫ push diag ≫ push collapse ▷ two
    rw [Category.id_comp,push_right,push_push]
    rfl
  oplax_right_unitality _ := by
    change (ρ_ two).inv = 𝟙 two ≫ push diag ≫ two ◁ push collapse
    rw [Category.id_comp,push_left,push_push]
    rfl

theorem left_entry (a b c d : two) :
    (push diag ▷ two ≫ (α_ two two two).hom ≫ two ◁ pull diag) (a,b) (c,d) =
      if (a,a,b) = (c,d,d) then 1 else 0 := by
  rw [push_right,pull_left,push_comp,comp_pull]
  split
  · rename_i e
    exact ite_eq_left e
  · rename_i e
    exact ite_eq_right e

theorem right_entry (a b c d : two) :
    (two ◁ push diag ≫ (α_ two two two).inv ≫ pull diag ▷ two) (a,b) (c,d) =
      if ((a,b),b) = ((c,c),d) then 1 else 0 := by
  rw [push_left,pull_right,push_comp,comp_pull]
  split
  · rename_i e
    exact ite_eq_left e
  · rename_i e
    exact ite_eq_right e

theorem middle_entry (a b c d : two) :
    (pull diag ≫ push diag) (a,b) (c,d) =
      ∑ i : two, (if (i,i) = (a,b) then 1 else 0) * (if (i,i) = (c,d) then 1 else 0 : ℕ) := by
  rw [comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg₂ (· * ·) <;> split
  all_goals first | exact ite_eq_left (by assumption) | exact ite_eq_right (by assumption)

theorem middle_simple (a b c d : two) :
    (pull diag ≫ push diag) (a,b) (c,d) = if a = b ∧ a = c ∧ a = d then 1 else 0 := by
  rw [middle_entry,Finset.sum_eq_single a]
  · simp only [Prod.mk.injEq, true_and,eq_self]
    split_ifs <;> grind
  · intro i _ n
    simp [n]
  · simp

instance : IsSeparableFrobenius paint where
  separable _ _ := by
    funext i j
    change (push diag ≫ pull diag) i j = (𝟙 two) i j
    rw [push_comp,← push_id]
    simp only [pull,push]
    split_ifs with h k k
    · rfl
    · exact (k (congrArg Prod.fst h).symm).elim
    · exact (h (congrArg diag k.symm)).elim
    · rfl
  frobenius _ _ _ := by
    change push diag ▷ two ≫ (α_ two two two).hom ≫ two ◁ pull diag =
      pull diag ≫ 𝟙 two ≫ push diag
    rw [Category.id_comp]
    funext ⟨a,b⟩ ⟨c,d⟩
    rw [left_entry,middle_simple]
    simp only [Prod.mk.injEq]
    split_ifs <;> grind
  frobenius_inv _ _ _ := by
    change two ◁ push diag ≫ (α_ two two two).inv ≫ pull diag ▷ two =
      pull diag ≫ 𝟙 two ≫ push diag
    rw [Category.id_comp]
    funext ⟨a,b⟩ ⟨c,d⟩
    rw [right_entry,middle_simple]
    simp only [Prod.mk.injEq]
    split_ifs <;> grind

end Colors
end CatLib.StringDiagram
