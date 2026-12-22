/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:39:01 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeFLong
public import CatLib.Models.WZW.Fields.SimpleGraph
public import CatLib.Models.WZW.Fields.WeightMove

/-! # Every nonvacuum F₄ label generates the category -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "O" => Weight.vacuum F₄ k
local notation "L" => Weight F₄ k
local notation "J" => Bool × Fin 12

theorem generating : Generating (V) := by
  intro P h hs
  refine vector_induction ?_ h
  intro a b j e p
  by_cases u : b = a
  · rwa [u]
  apply hs _ _ _ p
  rw [mult_ne,vector_verlinde hk a b u,ite_eq_left ⟨j,e⟩]
  exact one_ne_zero

private theorem nonloop (a : L) (p : mult (V) a a = 0) :
    a.val 2 = 0 ∧ a.val 3 = 0 := by
  have e := mult_cast (V) a a
  rw [p,Nat.cast_zero,vector_verlinde_self] at e
  split_ifs at e <;> norm_num at e
  tauto

private theorem other (a : L) (p : mult (V) a a = 0) (r : mult a (V) (V) ≠ 0) (q : a ≠ O) :
    ∃ h : 2 ≤ k, a = theta h := by
  have f := nonloop hk a p
  rw [mult_comm,mult_ne,vector_verlinde hk a _ (by
    intro u
    rw [← u] at f
    simp [vector] at f)] at r
  split at r
  · rename_i e
    obtain ⟨j,hj⟩ := e
    have v : (V).degree = ![0,0,0,1] := by
      ext i
      change Fin 4 at i
      fin_cases i <;> rfl
    rw [v] at hj
    have m := (sub_eq_iff_eq_add.mpr hj).symm
    have cases : ∀ l : J, (∀ i, 0 ≤ ((![0,0,0,1] : Fin 4 → ℤ) - step l) i) →
        ((![0,0,0,1] : Fin 4 → ℤ) - step l) 2 = 0 → ((![0,0,0,1] : Fin 4 → ℤ) - step l) 3 = 0 →
        (![0,0,0,1] : Fin 4 → ℤ) - step l = 0 ∨ (![0,0,0,1] : Fin 4 → ℤ) - step l = ![1,0,0,0] := by decide +kernel
    have c := cases j
    rw [← m] at c
    rcases c (fun i => Int.natCast_nonneg _) (by simp [Weight.degree,f.1]) (by simp [Weight.degree,f.2]) with l|l
    · exact (q (Weight.degree_injective (l.trans
        (by ext i; simp [Weight.degree,Weight.vacuum])))).elim
    have val : a.val = ![1,0,0,0] := by
      ext i
      apply Nat.cast_injective (R := ℤ)
      change Fin 4 at i
      have e := congrFun l i
      fin_cases i <;> simpa [Weight.degree] using e
    have bound := a.property
    rw [val,level_eq] at bound
    exact ⟨by simpa using bound,Subtype.ext val⟩
  contradiction

private theorem branch (a : L) (i : Fin 4) (hi : i.val < 2) (p : a.val i ≠ 0) :
    ∃ z, z ≠ O ∧ mult z (V) (V) ≠ 0 ∧ mult z a a ≠ 0 := by
  have choices : ∀ l : Fin 4, l.val < 2 → ∃ x y : J, step x ≠ step y ∧
      (∀ u, 0 ≤ (if l = u then 1 else 0) + step x u) ∧ F₄.signedLevel (step x) ≤ 0 ∧
      (∀ u, 0 ≤ (if l = u then 1 else 0) + step y u) ∧ F₄.signedLevel (step y) ≤ 0 := by
    intro l h
    fin_cases l
    · exact ⟨(true,4),(false,7),by decide +kernel⟩
    · exact ⟨(false,2),(true,8),by decide +kernel⟩
    all_goals contradiction
  obtain ⟨x,y,ne,u,r,w,s⟩ := choices i hi
  have le (j : Fin 4) : (if i = j then 1 else 0) ≤ a.degree j := by
    simp only [Weight.degree]
    split <;> subst_vars <;> omega
  refine a.branch (V) _ _ ne (fun j => (u j).trans (add_le_add_left (le j) _)) r
    (fun j => (w j).trans (add_le_add_left (le j) _)) s ?_
  intro b e
  obtain ⟨j,d⟩ : ∃ j, b.degree = a.degree + step j :=
    e.elim (fun r => ⟨x,r⟩) (fun r => ⟨y,r⟩)
  have h : b ≠ a := by
    intro eq
    rw [eq] at d
    exact step_ne_zero j (left_eq_add.mp d)
  rw [mult_ne,vector_verlinde hk a _ h,ite_eq_left ⟨j,d⟩]
  exact one_ne_zero

include hk in
theorem simple_graph : SimpleGraph F₄ k := by
  intro S s a m p
  apply (generating hk).all s
  by_contra ne
  have miss (x : L) (u : S x) : mult (V) x x = 0 := by
    by_contra e
    exact ne (s.diagonal u _ e)
  obtain ⟨i,h,r⟩ : ∃ i : Fin 4, i.val < 2 ∧ a.val i ≠ 0 := by
    have f := nonloop hk _ (miss a m)
    by_contra! z
    apply p
    apply Subtype.ext
    ext j
    change Fin 4 at j
    fin_cases j
    · exact z 0 (by decide)
    · exact z 1 (by decide)
    · exact f.1
    · exact f.2
  obtain ⟨z,q,e,d⟩ := branch hk a i h r
  have hz := s.diagonal m _ d
  obtain ⟨l,rfl⟩ := other hk z (miss _ hz) e q
  have y := s.mul (square l) hz hz
  have f := nonloop hk _ (miss _ y)
  simp [twice] at f

end CatLib.WZW.TypeF
