/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:12:55 +08:00
-/
module

public import CatLib.Models.WZW.Fields.VectorMoves
public import CatLib.Models.WZW.Fields.TypeDSector

/-! # Branching for vector multiplication in type D -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Corner
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "L" => Weight (T) k
local notation "V" => vector hn hk
local notation "R" => vector hn (k := 1) le_rfl
local notation "O" => Weight.vacuum (T) k
local notation "J" => Bool × Fin n
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)

theorem eps_level (j : Fin n) :
    (T).signedLevel (eps j) = if j.val ≤ 1 then 1 else 0 := by
  have e := doubled_first hn (eps j) (i₀) (i₁) rfl rfl
  simp only [doubled_eps hn, Fin.ext_iff] at e
  split_ifs at * <;> omega

private def fallback (i : Fin n) : J :=
  if i.val+2 = n then (true,spinNode hn true) else (false,i)

private theorem fallback_inj : Function.Injective (fallback hn) := by
  intro i j e
  simp only [fallback] at e
  split_ifs at e <;> simp_all [Fin.ext_iff]; omega

theorem branch (a : L) (ne : a ≠ O) (h : (T).level a.val < k ∨ a.qdim ≠ 1) :
    ∃ z, z ≠ O ∧ mult z (V) (V) ≠ 0 ∧ mult z a a ≠ 0 := by
  refine vector_branch a (V) step step_injective (shift_mult hn hk a) ne h
    (fallback hn) (fallback_inj hn) ?_ ?_
    (true,i₀) ?_ ?_ ?_ ?_
  · intro (i : Fin n) hi (l : Fin n)
    change 0 ≤ a.degree l + step (fallback hn i) l
    by_cases u : l = i
    · subst l
      unfold fallback; split <;> simp [Weight.degree,spinNode,step,eps,Fin.ext_iff] <;> split_ifs <;> omega
    simp only [Fin.ext_iff] at u
    unfold fallback; split <;> simp [Weight.degree,spinNode,step,eps,Fin.ext_iff] <;> split_ifs <;> omega
  · intro (i : Fin n) _
    unfold fallback
    split
    · simp [step,eps_level hn,spinNode,show ¬n-1 ≤ 1 by omega]
    simp only [step,Bool.false_eq_true,ite_false,map_neg,eps_level hn]
    split <;> omega
  · intro i; unfold fallback; split <;> simp [spinNode,Fin.ext_iff]; omega
  · intro (l : Fin n)
    change 0 ≤ eps (i₀) l
    simp [eps,Fin.ext_iff]
    split_ifs <;> omega
  · simp [step,eps_level hn]
  intro (i : Fin n) hi
  by_cases u : i.val = 0
  · left
    have e : i = i₀ := Fin.ext u
    exact ⟨R, vector_integral hn,by rw [e]; rfl,by simp [comark,u]⟩
  by_cases l : n ≤ i.val+2
  · left
    obtain ⟨r,hr⟩ : ∃ r, i = spinNode hn r := by
      by_cases z : i.val+1 = n
      · exact ⟨true,Fin.ext (by simp [spinNode]; omega)⟩
      exact ⟨false,Fin.ext (by simp [spinNode]; omega)⟩
    exact ⟨_,spin_integral hn r,by rw [hr]; rfl,by simp [comark,l]⟩
  right
  let j : Fin n := ⟨i.val+1,by omega⟩
  refine ⟨(true,j),by simp [fallback,show i.val+2 ≠ n by omega],?_,?_⟩
  · intro (m : Fin n)
    by_cases e : i = m
    · subst m
      simp only [j,Weight.degree,step,ite_true,eps,Fin.ext_iff]
      split_ifs <;> omega
    simp only [Fin.ext_iff] at e
    simp only [j,Weight.degree,step,ite_true,eps,Fin.ext_iff]
    split_ifs <;> omega
  simp only [step,ite_true,eps_level hn,j]
  split <;> omega

end CatLib.WZW.TypeD
