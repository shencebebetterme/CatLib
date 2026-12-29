/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:28:39 +08:00
-/
module

public import CatLib.Classification.RankFive.CyclicQuartic.PairTest

/-!
# Bounding the signed codegree in the cyclic case

The pair test gives `A < 72`. If the trace index vanishes then
`A ≤ 13`, and the nonzero Fourier square is a multiple of `4g`,
which still bounds `g`. This reduction needs no ramification test.
-/

@[expose] public section
namespace CatLib.RankFive.CyclicQuartic
open QuarticTrace
set_option maxHeartbeats 660000

variable {f g r k A u : ℕ} {q α : Fin 4 → ℝ}

private theorem checked (low : 4 ≤ f) (pos : 0 < r) (hi : f*r < 72)
    (next : f*r*k < 72) : check (f*r) r k = true := by
  have fv : f ≤ f*r := Nat.le_mul_of_pos_right f pos
  have fp : 0 < f := by omega
  have first := List.all_eq_true.mp computed (f-4) (List.mem_range.mpr (by omega))
  dsimp only at first
  rw [Nat.sub_add_cancel low] at first
  have rle : r ≤ 71/f := (Nat.le_div_iff_mul_le fp).mpr (by rw [mul_comm]; omega)
  have second := List.all_eq_true.mp first (r-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel pos] at second
  have kle : k ≤ 71/(f*r) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; omega)
  exact List.all_eq_true.mp second k (List.mem_range.mpr (by omega))

namespace Data
variable (h : Data f g r A q α)
include h

theorem cutoff_pair (tr : A = 4*r+g*k) (lt : u < A^2) (ns : ¬ IsSquare u)
    (cong : u+16*r^2 ≡ A^2 [MOD 4*g])
    (small : 1000*(4*(r-1)+(g-1)*k) < cap g * A) :
    A < 72 ∧ g < 72 := by
  have rp := h.pos
  have gp := h.g_low
  have b : cap g ≤ 708 := by unfold cap; split <;> decide
  have le := small.trans_le (Nat.mul_le_mul_right A b)
  rw [Nat.sub_mul (g) 1 k,one_mul,Nat.mul_sub 4 r 1,mul_one] at le
  have kp : 4*k ≤ g*k := Nat.mul_le_mul_right k gp
  have low : k ≤ g*k := by omega
  have a : A < 72 := by omega
  refine ⟨a,?_⟩
  by_cases z : k = 0
  · rw [z,mul_zero,add_zero] at tr
    rw [z,mul_zero] at le
    have bound : A ≤ 13 := by omega
    have val : A^2 = 16*r^2 := by rw [tr]; ring
    rw [val] at cong
    have div : 4*g ∣ u := Nat.modEq_zero_iff_dvd.mp <|
      Nat.ModEq.add_right_cancel' (16*r^2) (by simpa only [zero_add] using cong)
    have pos : 0 < u := Nat.pos_of_ne_zero (fun e => ns ⟨0,by simp [e]⟩)
    have q := Nat.le_of_dvd pos div
    nlinarith
  have := Nat.le_mul_of_pos_right g (Nat.pos_of_ne_zero z)
  omega

theorem products_test : ∃ u : ℕ, (coeff α 2)^2 = u ∧ u < A^2 ∧
    productsTest g r A u = true := by
  obtain ⟨k,tr,val⟩ := h.trace_index
  obtain ⟨u,sq,lt,ns,cong,small,test⟩ := h.test val
  obtain ⟨ahi,ghi⟩ := h.cutoff_pair tr lt ns cong small
  have all : check g r k = true := by
    rw [h.prod] at tr ghi ⊢
    exact checked h.low h.pos ghi (by omega)
  have dom := mem_residues (show 4*r ≤ A by omega) lt ns cong
  unfold check at all
  rw [← tr] at all
  rw [ite_eq_left (And.intro h.large (And.intro ahi small))] at all
  have ok := List.all_eq_true.mp all u dom
  refine ⟨u,sq,lt,?_⟩
  simpa only [ite_eq_left test] using ok

end Data
end CatLib.RankFive.CyclicQuartic
