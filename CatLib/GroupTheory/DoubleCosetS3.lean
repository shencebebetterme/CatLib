/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:32:50 +08:00
-/
module

public import CatLib.GroupTheory.DoubleCosetSeries
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases

/-! # The two double cosets of a point stabilizer in S₃

The support multiplication on the two labels is the Fibonacci rule.
The normal closure of the stabilizer is the whole group.
-/

@[expose] public section
namespace CatLib.DoubleCosetSupport.S3
open Equiv

abbrev G := Perm (Fin 3)
abbrev H : Subgroup G := MulAction.stabilizer G (0 : Fin 3)
abbrev s : G := swap 0 1
abbrev b : G := swap 1 2
local notation "q" => DoubleCoset.mk H H

theorem mem_iff (g : G) : g ∈ H ↔ g 0 = 0 := Iff.rfl

theorem different : q s ≠ q 1 := by
  rw [Ne, unit_iff, mem_iff]
  decide

theorem labels (g : G) : q g = q 1 ∨ q g = q s := by
  by_cases h : g 0 = 0
  · exact .inl (unit_iff.mpr h)
  right
  obtain ⟨u,hu,e⟩ : ∃ u ∈ H, (u * s) 0 = g 0 := by
    generalize g 0 = v at *
    fin_cases v
    · exact (h rfl).elim
    · exact ⟨1,H.one_mem,by decide⟩
    · exact ⟨b,(mem_iff _).mpr (by decide),by decide⟩
  have m : (u * s)⁻¹ * g ∈ H := by
    rw [mem_iff, Perm.mul_apply, ← e]
    exact (u*s).symm_apply_apply _
  exact (DoubleCoset.eq.mpr ⟨u,hu,_,m,by group⟩).symm

theorem square_support (a : Label H) : Occurs H (q s) (q s) a := by
  rw [← DoubleCoset.out_eq' a]
  rcases labels a.out with e | e
  · rw [e]
    exact ⟨s,s,rfl,rfl,unit_iff.mpr ((mem_iff _).mpr (by decide))⟩
  · rw [e]
    have h (g : G) (ne : g 0 ≠ 0) : q g = q s :=
      (labels g).resolve_left (mt unit_iff.mp ne)
    exact ⟨s*b,s*b,h _ (by decide),h _ (by decide),h _ (by decide)⟩

theorem normalStep_top : normalStep H ⊤ = ⊤ := by
  let K := normalStep H ⊤
  have le : H ≤ K := le_normalStep _ _
  have a : s ∈ K := by
    have e : s = swap (0 : Fin 3) 2 * b * (swap 0 2)⁻¹ := by
      ext i
      fin_cases i <;> decide
    exact Subgroup.subset_closure ⟨_,trivial,b,(mem_iff _).mpr (by decide),e⟩
  apply top_unique
  intro g _
  rcases labels g with e | e
  · exact le (unit_iff.mp e)
  obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.eq.mp e.symm
  exact K.mul_mem (K.mul_mem (le hx) a) (le hy)

theorem not_subnormal : ¬ H.IsSubnormal := by
  have constant (n : ℕ) : normalSeries H n = ⊤ := by
    induction n with
    | zero => rfl
    | succ n prev => rw [normalSeries, prev, normalStep_top]
  intro sub
  obtain ⟨n,term⟩ := (nilpotent_iff_subnormal H).mpr sub
  have top := (constant n).symm.trans ((trivial_iff H n).mp term)
  exact different (unit_iff.mpr (top.le (show s ∈ (⊤ : Subgroup G) from trivial)))

end CatLib.DoubleCosetSupport.S3
