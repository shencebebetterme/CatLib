/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:41:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallGraph

/-! # Negative loop scalar excludes tadpoles

An edge and its reverse carry reciprocal scalar weights. When their
outgoing sums are the negative of the positive eigenvalue, the weights
of the rising edges are forced by induction from the leaves. This also
applies to a hypothetical self-loop, where the weight must instead be one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.SmallGraph
open Finset
open scoped Classical
set_option maxHeartbeats 500000

variable {I : Type*} [Fintype I] (m : I → I → ℕ)
    (sym : ∀ i j, m i j = m j i) {r : ℝ} (d : I → ℝ) (pos : ∀ i, 0 < d i)
    (fp : ∀ i, ∑ j, (m i j : ℝ) * d j = r * d i) (small : r < 2)
    (z : I → I → ℂˣ) (row : ∀ i, ∑ j ∈ univ.filter (fun j => m i j ≠ 0),
      (↑(z i j) : ℂ) / z j i = -(r : ℂ))

include sym pos fp small row in
theorem rising_weight (i j : I) (e : m i j = 1) (le : d i ≤ d j) :
    (↑(z i j) : ℂ) / z j i * d i = -(d j : ℂ) := by
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) d)
  induction i using wf.induction generalizing j with
  | h i ih =>
    have a := congrArg (fun t : ℂ => t * (d i : ℂ)) (row i)
    rw [sum_filter,sum_mul,← sum_erase_add _ _ (mem_univ j), ite_eq_left (e.trans_ne one_ne_zero)] at a
    have b := congrArg (fun t : ℝ => -(t : ℂ)) (fp i)
    push_cast at b
    rw [← sum_erase_add _ _ (mem_univ j),e,Nat.cast_one,one_mul,neg_add,← sum_neg_distrib] at b
    have terms (k : I) (hk : k ∈ univ.erase j) :
        (if m i k ≠ 0 then (↑(z i k) : ℂ) / z k i else 0) * d i = -((m i k : ℂ) * d k) := by
      by_cases ne : m i k = 0
      · simp [ne]
      have one : m i k = 1 := le_antisymm (simple m sym d pos fp small i k) (Nat.pos_of_ne_zero ne)
      have l := (arm m sym d pos fp small i j e le k hk ne).1
      have h := ih k l i ((sym k i).trans one) l.le
      rw [ite_eq_left ne,one,Nat.cast_one,one_mul,← neg_eq_iff_eq_neg.mpr h]
      field_simp
    rw [sum_congr rfl terms,neg_mul] at a
    exact add_left_cancel (a.trans b.symm)

include sym pos fp small row in
theorem loopless_of_negative (i : I) : m i i = 0 := by
  by_contra ne
  have a := rising_weight m sym d pos fp small z row i i
    (le_antisymm (simple m sym d pos fp small i i) (Nat.pos_of_ne_zero ne)) le_rfl
  rw [div_self (Units.ne_zero _),one_mul] at a
  have b := congrArg Complex.re a
  simp only [Complex.neg_re,Complex.ofReal_re] at b
  linarith [pos i]

end CatLib.Frobenius.SmallGraph
