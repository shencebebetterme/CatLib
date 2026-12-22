/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:26:04 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Graph

/-! # Branching of the adjoint graph beyond the small E₈ levels -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "O" => Weight.vacuum E₈ k
local notation "L" => Weight E₈ k
local notation "J" => Bool × Fin 120

/-- Any dominant translation of nonpositive level remains in the alcove. -/
theorem _root_.CatLib.WZW.Weight.move {t : DynkinType} (a : Weight t k)
    (d : Fin t.rank → ℤ) (p : ∀ i, 0 ≤ a.degree i + d i) (l : t.signedLevel d ≤ 0) :
    ∃ b : Weight t k, b.degree = a.degree + d := by
  let b i := (a.degree i + d i).toNat
  have e : (fun i => (b i : ℤ)) = a.degree + d := funext fun i => Int.toNat_of_nonneg (p i)
  have le : (t.level b : ℤ) ≤ t.level a.val := by
    rw [← signedLevel_cast,e,map_add,← signedLevel_cast]
    exact add_le_of_nonpos_right l
  exact ⟨⟨b,(Int.ofNat_le.mp le).trans a.property⟩,e⟩

def first (i : Fin 8) : J := (false,![23,9,6,4,3,2,1,0] i)

def second (i : Fin 8) : J :=
  if i = 7 then (true,23) else (false,![119,51,27,10,14,24,46,0] i)

def minimum (i j : Fin 8) : ℤ := if i = j then (if i = 0 then 2 else 1) else 0

private theorem choices : ∀ i,
    step (first i) ≠ step (second i) ∧
    ∀ j, j = first i ∨ j = second i →
      (∀ u, 0 ≤ minimum i u + step j u) ∧ E₈.signedLevel (step j) ≤ 0 := by
  have check : ∀ i,
      step (first i) ≠ step (second i) ∧
      ((∀ u, 0 ≤ minimum i u + step (first i) u) ∧ E₈.signedLevel (step (first i)) ≤ 0) ∧
      ((∀ u, 0 ≤ minimum i u + step (second i) u) ∧ E₈.signedLevel (step (second i)) ≤ 0) := by
    decide +kernel
  exact fun i => ⟨(check i).1,fun j h => h.elim
    (fun e => e.symm ▸ (check i).2.1) (fun e => e.symm ▸ (check i).2.2)⟩

theorem branches (a : L) (h : 5 ≤ k) (p : E₈.level a.val = k) :
    ∃ x y, x ≠ y ∧ mult (V) a x ≠ 0 ∧ mult (V) a y ≠ 0 := by
  obtain ⟨i,e⟩ : ∃ i : Fin 8, minimum i i ≤ a.degree i := by
    by_contra! no
    rw [level_eq] at p
    have h0 := no 0
    have h1 := no 1
    have h2 := no 2
    have h3 := no 3
    have h4 := no 4
    have h5 := no 5
    have h6 := no 6
    have h7 := no 7
    norm_num [minimum,Weight.degree] at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  have choose (j : J) (r : j = first i ∨ j = second i) :
      ∃ b : L, b.degree = a.degree + step j ∧ mult (V) a b ≠ 0 := by
    obtain ⟨low,lev⟩ := (choices i).2 j r
    have ub (u : Fin 8) : minimum i u ≤ a.degree u := by
      by_cases v : u = i
      · rwa [v]
      rw [minimum,ite_eq_right (Ne.symm v)]
      exact Int.natCast_nonneg _
    obtain ⟨b,d⟩ := a.move _ (fun u => (low u).trans (add_le_add_left (ub u) _)) lev
    have ne : b ≠ a := by
      intro eq
      rw [eq] at d
      exact step_ne_zero j (left_eq_add.mp d)
    refine ⟨b,d,?_⟩
    rw [mult_ne,adjoint_verlinde hk _ _ ne,ite_eq_left ⟨j,d⟩]
    exact one_ne_zero
  obtain ⟨x,l,u⟩ := choose _ (Or.inl rfl)
  obtain ⟨y,r,v⟩ := choose _ (Or.inr rfl)
  exact ⟨x,y,fun g => (choices i).1 (add_left_cancel
    (l.symm.trans ((congrArg Weight.degree g).trans r))),u,v⟩

theorem high {S : L → Prop} (s : FusionClosed S) (a : L) (m : S a) (p : a ≠ O)
    (h : 5 ≤ k) : S (V) := by
  rcases a.property.eq_or_lt with q|q
  · obtain ⟨_,_,ne,u,v⟩ := branches hk a h q
    obtain ⟨z,r,f,g⟩ := common_diagonal ne u v
    exact s.diagonal (s.diagonal m z g) _ (loop hk z r
      (lt_of_le_of_lt (neighbor_level hk z f) h))
  exact s.diagonal m _ (loop hk a p q)

end CatLib.WZW.TypeE8
