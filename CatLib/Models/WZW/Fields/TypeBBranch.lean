/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:12:55 +08:00
-/
module

public import CatLib.Models.WZW.Fields.VectorMoves
public import CatLib.Models.WZW.Fields.TypeBSector

/-! # Branching for vector multiplication in type B -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Corner
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => B n hn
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

theorem branch (a : L) (ne : a ≠ O) (h : (T).level a.val < k ∨ a.qdim ≠ 1)
    (zero : a.val (spinNode hn) = 0) :
    ∃ z, z ≠ O ∧ mult z (V) (V) ≠ 0 ∧ mult z a a ≠ 0 := by
  refine vector_branch a (V) step step_injective (shift_mult hn hk a) ne h
    (fun i => (false,i)) (fun _ _ e => congrArg Prod.snd e) ?_ ?_
    (true,i₀) ?_ ?_ ?_ ?_
  · intro (i : Fin n) hi (l : Fin n)
    change 0 ≤ a.degree l + step (false,i) l
    by_cases u : l = i
    · subst l
      have last : i.val+1 ≠ n := fun e => hi ((congrArg a.val (show i = spinNode hn from Fin.ext (by simp [spinNode]; omega))).trans zero)
      simp only [Weight.degree,step,Bool.false_eq_true,ite_false,ite_true,eps,Pi.neg_apply]
      split_ifs <;> omega
    simp only [Fin.ext_iff] at u
    simp only [Weight.degree,step,Bool.false_eq_true,ite_false,eps,Pi.neg_apply,Fin.ext_iff]
    split_ifs <;> omega
  · intro (i : Fin n) _
    simp only [step,Bool.false_eq_true,ite_false,map_neg,eps_level hn]
    split <;> omega
  · exact fun _ e => Bool.false_ne_true (congrArg Prod.fst e)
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
  have l : i.val+1 ≠ n := fun e => hi ((congrArg a.val (show i = spinNode hn from
    Fin.ext (by simp [spinNode]; omega))).trans zero)
  right
  let j : Fin n := ⟨i.val+1,by omega⟩
  refine ⟨(true,j),by simp ,?_,?_⟩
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

end CatLib.WZW.TypeB
