/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:09:59 +08:00
-/
module

public import CatLib.Models.Dihedral.Symbols
public import CatLib.FusionCategory.FSymbol.RootReconstruction
public import CatLib.FusionCategory.Matrix.Coherent

/-! # Initial entries for triangular reconstruction in the dihedral gauge

The implicit initial entries are zero outside the allowed channels and
one on a channel with a unit input. A finite list records just the
remaining initial data, including the marked parameter.
-/

@[expose] public section
namespace CatLib.Dihedral.Symbols
open FSymbol Pentagon

variable {r m : ℕ} [NeZero m] [NeZero r]
    (N : Fin r → Fin r → Fin r → Prop) (A : RootTerm.Table r m)
    (P : RootTerm.Plan r) (seed : List (Cell (Fin r)))

abbrev Starts :=
  ∀ a b x, N a b x → ∀ c t, N x c t → ∀ y, N b c y → N a y t →
    (P (a,b,c,t,x,y)).1 = 0 →
    if a = 0 ∨ b = 0 ∨ c = 0 then A a b c t x y = ⟨2,0⟩ else (a,b,c,t,x,y) ∈ seed

def Initial (F : Fin r → Fin r → Fin r → Fin r → Fin r → Fin r → ℂ) (z : ℂ)
    (s : Cell (Fin r)) := atCell F s = RootTerm.half z (atCell A s)

variable {N A P seed} [∀ a b c, Decidable (N a b c)] {z : ℂ}
    {F G : Fin r → Fin r → Fin r → Fin r → Fin r → Fin r → ℂ}

theorem reconstruct (h : FusionMat.Coherent N F G 0) (hz : z ≠ 0)
    (s : Supported N (evaluate A z)) (start : Starts N A P seed)
    (solve : ∀ a b c d x y, RootTerm.Solves A 2 P (a,b,c,d,x,y))
    (initial : ∀ q ∈ seed, Initial A F z q) : F = evaluate A z := by
  have e : RootTerm.scaled A 2 z = evaluate A z := by
    funext a b c d x y
    norm_num [RootTerm.scaled]
  rw [← e]
  refine RootTerm.reconstruct (by decide) hz h.2.1 P ?_ ?_
  · rintro ⟨a,b,c,d,x,y⟩
    exact solve a b c d x y
  rintro ⟨a,b,c,d,x,y⟩ hp
  rw [e]
  change F a b c d x y = evaluate A z a b c d x y
  by_cases q : N a b x ∧ N x c d ∧ N b c y ∧ N a y d
  · obtain ⟨i,j,k,l⟩ := q
    have v := start a b x i c d j y k l hp
    split at v
    · rename_i w
      rw [evaluate_apply,v]
      norm_num
      have L := h.2.2.2.2.1
      have R := h.2.2.2.2.2
      rcases w with rfl|rfl|rfl
      · obtain rfl := (L _ _).mp i
        obtain rfl := (L _ _).mp l
        exact h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 L k
      · obtain rfl := (R _ _).mp i
        obtain rfl := (L _ _).mp k
        exact h.2.2.2.1 _ _ _ j
      · obtain rfl := (R _ _).mp k
        obtain rfl := (R _ _).mp j
        exact h.2.2.2.1.right_unit h.2.1 h.1 h.2.2.1 R i
    exact (initial _ v).trans (RootTerm.half_eq _ _)
  exact (h.1.eq_zero q).trans (s.eq_zero q).symm

end CatLib.Dihedral.Symbols
