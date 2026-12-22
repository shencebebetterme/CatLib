/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:17:55 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeBPositiveDouble

/-! # Negative doubled vector weights in type B -/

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
open DoubleRow

def clear (a : L) := ∀ i : Fin n, n ≤ i.val+1 → a.val i = 0

theorem negative_double (h₃ : 3 ≤ k) (a c : L) (b : (T).level a.val ≤ 2)
    (h : a = O ∨ a = c) (q : clear hn a) (j : Fin n) :
    entry a c (-eps j + -eps j) = 0 := by
  have l (i m : Fin n) : (T).signedLevel (-eps i + -eps m) ≤ 2 := by
    rw [map_add,map_neg,map_neg,eps_level hn,eps_level hn]
    split_ifs <;> omega
  have z (i : Fin n) (e : n ≤ i.val+1) : a.degree i = 0 := by simp [Weight.degree,q i e]
  by_cases last : j.val+1 = n
  · let r : Fin n := ⟨n-2,by omega⟩
    have u : r.val+2 = n := by simp [r]; omega
    have m : eps j j = 2 := by simp [eps,last]; omega
    rw [fold a c _ j (eps j) (by
      rw [Pi.add_apply,Pi.neg_apply,m,z j (by omega),← eps_last hn j last]
      norm_num
      ring),neg_eq_zero]
    refine absent a c h _ r ?_ ?_ ?_ b h₃
    · simp [eps,Fin.ext_iff]
      split_ifs <;> omega
    · intro (i : Fin n)
      simp [eps,Weight.degree,Fin.ext_iff]
      split_ifs <;> omega
    rw [eps_level hn]
    split_ifs <;> omega
  let i : Fin n := ⟨j.val+1,by omega⟩
  have ji : j.val+1 = i.val := rfl
  have m : eps j j = 1 := by simp [eps,last]
  by_cases p : a.val j = 0
  · rw [fold a c _ j (-eps j + -eps i) (by
      rw [Pi.add_apply,Pi.neg_apply,m,show a.degree j = 0 by simp [Weight.degree,p],
        show (T).cartan j = eps j - eps i from eq_sub_of_add_eq' (eps_step hn j i ji)]
      norm_num
      abel)]
    by_cases e : j.val+2 = n
    · have w : i.val+1 = n := by omega
      have u : eps j i = 0 := by simp [eps,Fin.ext_iff]; split_ifs <;> omega
      have v : eps i i = 2 := by simp [eps,w]; omega
      rw [fold a c _ i (-eps j) (by
        rw [Pi.add_apply,Pi.neg_apply,Pi.neg_apply,u,v,z i (by omega),← eps_last hn i w]
        norm_num),neg_neg]
      refine absent a c h _ j (by simp [m]) ?_ ?_ b h₃
      · intro (r : Fin n)
        simp [eps,Weight.degree,Fin.ext_iff]
        split_ifs <;> omega
      rw [map_neg,eps_level hn]
      split <;> omega
    rw [neg_eq_zero]
    refine absent a c h _ i ?_ ?_ (l j i) b h₃
    · simp [eps,Fin.ext_iff]
      split_ifs <;> omega
    intro (r : Fin n)
    simp [eps,Weight.degree,Fin.ext_iff]
    split_ifs <;> omega
  have ac := h.resolve_left (fun u => p (by rw [u]; rfl))
  subst c
  refine off a _ j (by simp [m]) ?_ (l j j) b h₃
  intro (r : Fin n)
  by_cases e : r = j
  · subst r
    simp [m,Weight.degree]
    omega
  simp only [Fin.ext_iff] at e
  simp [eps,Weight.degree,Fin.ext_iff]
  split_ifs <;> omega

end CatLib.WZW.TypeB
