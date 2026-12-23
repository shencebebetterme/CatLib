/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:47:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.CyclicIndices
public import CatLib.HopfAlgebra.HigherIndicators.Words
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Trace contractions along cycles of a winding -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.Cyclic
open HigherIndicator.Words
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [CommSemiring k] [Fintype ι] [DecidableEq ι]

theorem paths (m : ℕ) (A : Fin (m+1) → Matrix ι ι k) (i j : ι) :
    ∑ v : Fin m → ι, ∏ a, A a (front i v a) (back v j a) =
      (List.ofFn A).prod i j := by
  induction m generalizing i with
  | zero =>
    have e (v : Fin 0 → ι) : back v j = front j v := by
      funext t
      obtain rfl : t = 0 := Fin.ext (by simp)
      rfl
    simp [e,List.ofFn_succ,front]
  | succ m ih =>
    rw [sum_front,List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ih,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [back_front,Fin.prod_univ_succ]
    simp only [front,Fin.cons_zero,Fin.cons_succ]

theorem cycle {n : ℕ} [NeZero n] (A : Fin n → Matrix ι ι k) :
    ∑ v : Fin n → ι, ∏ a, A a (v a) (v (finRotate n a)) =
      (List.ofFn A).prod.trace := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [sum_front]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ v : Fin n → ι, ∏ a, A a (front i v a) (left (front i v) a) = _
    simp_rw [left_front]
    exact paths n A i i

variable {n : ℕ} [NeZero n] (r : ℤ)

/-- Closing the indices of an inhomogeneous matrix word with winding r
gives one ordered trace per cycle, even when r is zero or negative. -/
theorem traces (A : Fin n → Matrix ι ι k) :
    ∑ v : Fin n → ι, ∏ i, A i (v i) (v (shift n r i)) =
      ∏ a : Fin (count n r), (List.ofFn (fun b => A (slot n r a b))).prod.trace := by
  simp_rw [← cycle]
  rw [Fintype.prod_sum]
  let e : (Fin n → ι) ≃ (Fin (count n r) → Fin (period n r) → ι) :=
    ((slots n r).symm.arrowCongr (Equiv.refl ι)).trans (Equiv.curry _ _ _)
  refine Fintype.sum_equiv e _ _ fun v => ?_
  rw [← (slots n r).prod_comp,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  change A (slot n r a b) _ (v (shift n r (slot n r a b))) = _
  rw [slot_shift]
  rfl

end CatLib.HopfIndicator.Cyclic
