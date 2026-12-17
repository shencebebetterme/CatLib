/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:14:42 +08:00
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-! # Extending colors from the boundary of a partition

Compatible boundary colors extend by assigning independent colors to blocks
that do not meet the boundary. The count also allows an empty set of colors.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open scoped Classical

variable {A B K : Type*} (b : A → B) (x : A → K)

/-- Boundary points in the same block must have the same color. -/
def Compatible : Prop := ∀ i j, b i = b j → x i = x j

/-- Blocks that are disjoint from the boundary. -/
abbrev Interior := {j : B // j ∉ Set.range b}

/-- Colorings of all blocks with the prescribed boundary values. -/
abbrev Extensions := {c : B → K // ∀ i, c (b i) = x i}

/-- Prescribe the value of an incident block using any one of its boundary points. -/
def extend (f : Interior b → K) (j : B) : K :=
  if hj : ∃ i, b i = j then x hj.choose else f ⟨j,hj⟩

/-- With compatible boundary colors, precisely the interior blocks can be colored freely. -/
def extensionsEquiv (h : Compatible b x) : Extensions b x ≃ (Interior b → K) where
  toFun c j := c.val j
  invFun f := ⟨extend b x f, by
    intro i
    have e : ∃ a, b a = b i := ⟨i,rfl⟩
    simp only [extend, dite_eq_left e]
    exact h _ i e.choose_spec⟩
  left_inv c := by
    apply Subtype.ext
    funext j
    by_cases hj : ∃ i, b i = j
    · change extend b x (fun v => c.val v.val) j = c.val j
      simp only [extend, dite_eq_left hj]
      rw [← c.property hj.choose, hj.choose_spec]
    · exact dite_eq_right hj
  right_inv f := by
    apply funext
    intro j
    change extend b x f j.val = f j
    exact dite_eq_right j.property

/-- Every interior block contributes one factor equal to the number of colors. -/
theorem card_extensions [Finite B] [Finite K] :
    Nat.card (Extensions b x) = if Compatible b x then Nat.card K ^ Nat.card (Interior b) else 0 := by
  classical
  by_cases h : Compatible b x
  · rw [ite_eq_left h, Nat.card_congr (extensionsEquiv b x h), Nat.card_fun]
  · rw [ite_eq_right h]
    let : IsEmpty (Extensions b x) := ⟨fun c => h (fun i j hij => by
      rw [← c.property i, ← c.property j, hij])⟩
    exact Nat.card_of_isEmpty

end CatLib.PartitionDiagram
