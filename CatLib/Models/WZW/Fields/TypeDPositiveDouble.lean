/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:16:52 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDBranch
public import CatLib.Models.WZW.Fields.DoubleRow

/-! # Positive doubled vector weights in type D -/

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
open DoubleRow

theorem positive_double (h₃ : 3 ≤ k) (a c : L) (b : (T).level a.val ≤ 2)
    (h : a = O ∨ a = c) (j : Fin n) :
    entry a c (eps j + eps j) =
      (if j.val = 0 then (if eps (i₀) + eps (i₀) + a.degree = c.degree then 1 else 0) else 0) -
      (if j.val = 1 then (if eps (i₁) + eps (i₀) + a.degree = c.degree then 1 else 0) else 0) := by
  have l (i m : Fin n) : (T).signedLevel (eps i + eps m) ≤ 2 := by
    rw [map_add, eps_level hn,eps_level hn]
    split_ifs <;> omega
  by_cases z : j.val = 0
  · have u : j = i₀ := Fin.ext z
    rw [ite_eq_left z,ite_eq_right (show j.val ≠ 1 by omega),sub_zero,← u]
    refine DoubleRow.eval a c _ ?_ (l j j) b h₃
    intro (r : Fin n)
    simp [eps,Weight.degree,Fin.ext_iff,z]
    split_ifs <;> omega
  rw [ite_eq_right z,zero_sub]
  let i : Fin n := ⟨j.val-1,by omega⟩
  have ij : i.val+1 = j.val := by simp only [i]; omega
  by_cases p : a.val i = 0
  · have m : eps j i = -1 := by
      simp [eps,Fin.ext_iff,ij,show j.val ≠ i.val by omega]
      omega
    rw [fold a c _ i (eps j + eps i) (by
      rw [Pi.add_apply,m,show a.degree i = 0 by simp [Weight.degree,p]]
      norm_num
      rw [add_assoc,eps_step hn i j ij])]
    congr 1
    have lo (r : Fin n) : -1 ≤ (eps j + eps i) r + a.degree r := by
      simp [eps,Weight.degree,Fin.ext_iff]
      split_ifs <;> omega
    by_cases u : j.val = 1
    · rw [ite_eq_left u,DoubleRow.eval a c _ lo (l j i) b h₃,
        show i = i₀ by exact Fin.ext (by simp; omega),show j = i₁ by exact Fin.ext u]
    rw [ite_eq_right u]
    let r : Fin n := ⟨j.val-2,by omega⟩
    apply absent a c h _ r _ lo (l j i) b h₃
    simp [r,eps,Fin.ext_iff]
    split_ifs <;> omega
  have ac := h.resolve_left (fun u => p (by rw [u]; rfl))
  subst c
  have neq : eps (i₁) + eps (i₀) + a.degree ≠ a.degree := by
    intro e
    have u := congrFun (add_eq_right.mp e) (i₁)
    simp [eps,Fin.ext_iff] at u
    split_ifs at u <;> omega
  simp only [ite_eq_right neq,ite_self,neg_zero]
  refine off a _ i ?_ ?_ (l j j) b h₃
  · simp [eps,Fin.ext_iff]
    split_ifs <;> omega
  intro (r : Fin n)
  by_cases e : r = i
  · subst r
    simp [eps,Weight.degree,Fin.ext_iff]
    split_ifs <;> omega
  simp only [Fin.ext_iff] at e
  simp [eps,Weight.degree,Fin.ext_iff]
  split_ifs <;> omega

end CatLib.WZW.TypeD
