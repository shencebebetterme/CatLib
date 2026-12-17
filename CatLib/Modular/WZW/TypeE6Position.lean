/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:45:27 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Parents
public import CatLib.Modular.WZW.TypeE6Phase

/-! # The separating phase gap for an E₆ row

Except for the horizontal branch through node one, every allowable
letter outside the two distinguished targets lies strictly below them.
A horizontal exchange of end nodes can leave the principal period only
when its target has smaller secondary size.
-/

@[expose] public section
namespace CatLib.WZW.TypeE6
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {k l : ℕ}

def gap (a : Weight .E₆ k) (s : Bool) (i : Fin 27) : ℤ :=
  signedPosition a.val s (topIndex s) - signedPosition a.val s i

theorem gap_top (a : Weight .E₆ k) (s : Bool) : gap a s (topIndex s) = 0 := sub_self _

private def coeff (s : Bool) (i : Fin 27) (m : Fin 6) : ℤ :=
  if s then simpleCoeff i m else -simpleCoeff i m

private theorem gap_sum (a : Weight .E₆ k) (s : Bool) (i : Fin 27) :
    gap a s i = ∑ m, (coeff s (topIndex s) m - coeff s i m) * ((a.val m : ℤ)+1) := by
  cases s <;> simp [gap,signedPosition,position,triplePair,coeff,Fin.sum_univ_succ] <;> ring

private def Below (s : Bool) (i j : Fin 27) : Prop :=
  (∀ m, coeff s i m ≤ coeff s j m) ∧ (∃ m, coeff s i m < coeff s j m)

private theorem gap_lt_of_below (a : Weight .E₆ k) (s : Bool) (i j : Fin 27)
    (h : Below s i j) : gap a s j < gap a s i := by
  rw [gap_sum,gap_sum]
  apply sum_lt_sum
  · exact fun m _ => mul_le_mul_of_nonneg_right (sub_le_sub_left (h.1 m) _) (by positivity)
  obtain ⟨m,hm⟩ := h.2
  exact ⟨m,mem_univ _,mul_lt_mul_of_pos_right (sub_lt_sub_left hm _) (by positivity)⟩

private theorem below_top : ∀ s i, i ≠ topIndex s → Below s i (topIndex s) := by
  unfold Below
  decide +kernel

theorem gap_pos (a : Weight .E₆ k) (s : Bool) (i : Fin 27) (hi : i ≠ topIndex s) :
    0 < gap a s i := by
  rw [← gap_top a s]
  exact gap_lt_of_below a s _ _ (below_top s i hi)

theorem gap_nonneg (a : Weight .E₆ k) (s : Bool) (i : Fin 27) :
    0 ≤ gap a s i := by
  rcases eq_or_ne i (topIndex s) with rfl|h
  · rw [gap_top]
  exact (gap_pos a s i h).le

private theorem comparison : ∀ (i : Fin 27),
    (i ≠ 0 → i ≠ 1 → Below true i 1) ∧
    (i ≠ 26 → i ≠ 25 → Below false i 25) ∧
    (i ≠ 26 → i ≠ 24 → 0 ≤ step (false,i) 5 → Below false i 24) ∧
    (i ≠ 0 → i ≠ 5 → 0 ≤ eps i 0 → 0 ≤ eps i 2 → 0 ≤ eps i 3 → 0 ≤ eps i 4 →
      Below true i 5 ∨ i = 6) := by
  unfold Below
  decide +kernel

theorem gap_order (a : Weight .E₆ k) (x : Weight .E₆ l) (s : Bool) (i : Fin 27)
    (h : x.degree = a.degree + step (s,i)) (hi : i ∉ newIndices a s) :
    gap a s (lastIndex a s) < gap a s i ∨
      (s = true ∧ i = 6 ∧ x.val 0 = 0 ∧ x.val 2 = 0 ∧ x.val 3 = 0) := by
  have e (m : Fin 6) : (x.val m : ℤ) = (a.val m : ℤ) + step (s,i) m := congrFun h m
  have nn (m : Fin 6) (hm : a.val m = 0) : 0 ≤ step (s,i) m := by
    have := e m
    omega
  rw [mem_newIndices,not_or] at hi
  have hi' := hi.2
  obtain ⟨p,q,r,u⟩ := comparison i
  cases s
  · simp only [lastIndex,Bool.false_eq_true,ite_false] at hi' ⊢
    split_ifs at hi' ⊢
    · exact Or.inl (gap_lt_of_below _ _ _ _ (q hi.1 hi'))
    · rename_i _ hm
      exact Or.inl (gap_lt_of_below _ _ _ _ (r hi.1 hi' (nn 5 hm.2.2.1)))
    · exact Or.inl (gap_lt_of_below _ _ _ _ (below_top _ _ hi.1))
  simp only [lastIndex,ite_true] at hi' ⊢
  split_ifs at hi' ⊢
  · exact Or.inl (gap_lt_of_below _ _ _ _ (p hi.1 hi'))
  · rename_i _ hm
    obtain ⟨_,h₀,h₂,h₄,h₃⟩ := hm
    rcases u hi.1 hi' (nn 0 h₀) (nn 2 h₂) (nn 3 h₃) (nn 4 h₄) with h'|rfl
    · exact Or.inl (gap_lt_of_below _ _ _ _ h')
    have ee (m : Fin 6) (ha : a.val m = 0) (he : step (true,6) m = 0) : x.val m = 0 := by
      have := e m
      omega
    exact Or.inr ⟨trivial,rfl,ee 0 h₀ (by decide),ee 2 h₂ (by decide),ee 3 h₃ (by decide)⟩
  · exact Or.inl (gap_lt_of_below _ _ _ _ (below_top _ _ hi.1))

private theorem bounds : ∀ s i, 0 ≤ stepLevel s i →
    (stepLevel s i = 0 → -4 ≤ stepSize s i) → i ≠ 14 →
    ∀ m, coeff s (topIndex s) m - coeff s i m ≤ 3 * (E₆.comark m : ℤ) := by
  decide +kernel

private theorem gap_lt_aux (a : Weight .E₆ k) (s : Bool) (i : Fin 27)
    (hi : i ≠ 14) (hl : 0 ≤ stepLevel s i) (hz : stepLevel s i = 0 → -4 ≤ stepSize s i) :
    gap a s i < 3 * (E₆.shiftedLevel k : ℤ) := by
  rw [gap_sum]
  apply lt_of_le_of_lt (sum_le_sum (fun m _ =>
    mul_le_mul_of_nonneg_right (bounds s i hl hz hi m) (show 0 ≤ (a.val m : ℤ)+1 by positivity)))
  have hp := a.property
  rw [level_eq] at hp
  simp [shiftedLevel,comark,rank,Fin.sum_univ_succ]
  omega

theorem gap_last_lt (a : Weight .E₆ k) (s : Bool) :
    gap a s (lastIndex a s) < 3 * (E₆.shiftedLevel k : ℤ) := by
  cases s <;> apply gap_lt_aux <;>
    simp only [lastIndex,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> decide

theorem gap_bound (a : Weight .E₆ k) (x : Weight .E₆ l) (s : Bool) (i : Fin 27)
    (h : x.degree = a.degree + step (s,i)) (hl : 0 ≤ stepLevel s i)
    (hs : stepLevel s i = 0 → size a ≤ size x) :
    gap a s i < 3 * (E₆.shiftedLevel k : ℤ) := by
  have e₀ : (x.val 0 : ℤ) = (a.val 0 : ℤ) + step (s,i) 0 := congrFun h 0
  have e₅ : (x.val 5 : ℤ) = (a.val 5 : ℤ) + step (s,i) 5 := congrFun h 5
  have eh := baseSize_eq_add a x s i h
  unfold size at hs
  by_cases hi : i = 14
  · subst i
    specialize hs ((show ∀ s, stepLevel s 14 = 0 by decide) s)
    have hp := a.property
    rw [level_eq] at hp
    cases s <;> norm_num [gap,topIndex,signedPosition,position,triplePair,simpleCoeff,stepSize,
      step,eps,shiftedLevel] at e₀ e₅ eh ⊢ <;> omega
  apply gap_lt_aux a s i hi hl
  intro hz
  have hb : ∀ s i j, -1 ≤ step (s,i) j ∧ step (s,i) j ≤ 1 := by decide +kernel
  have := hb s i 0
  have := hb s i 5
  specialize hs hz
  omega

end CatLib.WZW.TypeE6
