/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.RegularProfiles
public import CatLib.FusionRing.FibonacciAction

/-! # A trace obstruction for two Fibonacci actions

If the dimensions of a vertex in a selected set `L` are multiplied by
`φ`, the result lies at a level in `H`. Assume the sets are disjoint.
Each Fibonacci action has at least `#L` loops on `L ∪ H`. Two of them
therefore have at least `#L - #H` common loops, which give a lower bound
on the trace of their product.
-/

@[expose] public section
namespace CatLib.MoritaClassification.FourPivot
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → Weight)
    {A B : Matrix ι ι ℤ} (ha : IsFibonacciAction A) (hb : IsFibonacciAction B)
    (pa : ∀ i, A i i = 0 → w (ha.partner i) = increase (w i))
    (pb : ∀ i, B i i = 0 → w (hb.partner i) = increase (w i))

def bit (b : Bool) : ℤ := if b then 1 else 0

private theorem flip (v : Weight) :
    plus (increase v) = minus v ∧ minus (increase v) = plus v := by
  have beq (p q : Prop) [Decidable p] [Decidable q] (pq : p ↔ q) : decide p = decide q := by
    by_cases h : p
    · simp [h,pq.mp h]
    simp [h,mt pq.mpr h]
  simp only [increase, plus, minus]
  constructor <;> apply beq <;> constructor <;> intro h <;> nlinarith

include pa in
/-- The norm sign alternates on each matched pair. -/
theorem sign_count :
    ∑ i, (if plus (w i) then 1 else 0 : ℕ) = ∑ i, (if minus (w i) then 1 else 0 : ℕ) := by
  let e : ι ≃ ι := ⟨ha.partner, ha.partner, ha.involutive, ha.involutive⟩
  rw [← e.sum_comp (fun i => if minus (w i) then 1 else (0 : ℕ))]
  apply sum_congr rfl
  intro i _
  have eq : minus (w (e i)) = plus (w i) := by
    change minus (w (ha.partner i)) = _
    rcases ha.diag i with z|z
    · rw [pa i z, (flip _).2]
    have y : A (ha.partner i) (ha.partner i) = 0 := by have := ha.one_loop i; omega
    have q := pa _ y
    rw [ha.involutive i] at q
    rw [q,(flip _).1]
  rw [eq]

private theorem image (n : Fin 3) (v : Weight) (h : low n v) : high n (increase v) := by
  simp only [low, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl|rfl <;> simp [high]

private theorem disjoint (n : Fin 3) (v : Weight) (h : low n v) : high n v = false := by
  simp only [low, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl|rfl <;> fin_cases n <;> decide

private def weight (n : Fin 3) (v : Weight) := bit (low n v) + bit (high n v)

include pa in
private theorem loops (n : Fin 3) :
    ∑ i, bit (low n (w i)) ≤ ∑ i, weight n (w i) * A i i := by
  let e : ι ≃ ι := ⟨ha.partner, ha.partner, ha.involutive, ha.involutive⟩
  simp only [weight,add_mul,sum_add_distrib]
  rw [← e.sum_comp (fun i => bit (high n (w i)) * A i i), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have adj : A i i + A (e i) (e i) = 1 := ha.one_loop i
  rcases ha.diag i with z|z
  · have nxt : A (e i) (e i) = 1 := by omega
    rw [z,nxt, mul_zero, zero_add,mul_one]
    by_cases lo : low n (w i)
    · have hh : high n (w (e i)) := (pa i z).symm ▸ image n (w i) lo
      simp [bit,lo,hh]
    simp [bit,lo]
    split <;> norm_num
  have nxt : A (e i) (e i) = 0 := by omega
  rw [z,nxt,mul_one,mul_zero,add_zero]

include pa pb in
theorem trace_bound (n : Fin 3) :
    ∑ i, bit (low n (w i)) ≤ (A * B).trace + ∑ i, bit (high n (w i)) := by
  have both : ∑ i, weight n (w i) * A i i + ∑ i, weight n (w i) * B i i ≤
      (A * B).trace + ∑ i, weight n (w i) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have ge : A i i * B i i ≤ (A * B) i i :=
      single_le_sum (f := fun j => A i j * B j i)
        (fun j _ => mul_nonneg (ha.nonneg i j) (hb.nonneg j i)) (mem_univ i)
    have h : weight n (w i) = 0 ∨ weight n (w i) = 1 := by
      by_cases a : low n (w i)
      · simp [weight,bit,a,disjoint n _ a]
      simp [weight,bit,a]
    rcases h with z|z <;> rcases ha.diag i with x|x <;> rcases hb.diag i with y|y <;>
      rw [z,x,y] <;> rw [x,y] at ge <;> linarith
  have bound := (add_le_add (loops w ha pa n) (loops w hb pb n)).trans both
  simp only [weight,sum_add_distrib] at bound
  omega

include pa pb in
theorem small_trace (eq : (A * B).trace = 4) (n : Fin 3) :
    ∑ i, (if low n (w i) then 1 else 0 : ℕ) <
      (∑ i, (if high n (w i) then 1 else 0 : ℕ)) + 5 := by
  have q := trace_bound w ha hb pa pb n
  rw [eq] at q
  have r : ∑ i, (if low n (w i) then 1 else 0 : ℕ) ≤
      4 + ∑ i, (if high n (w i) then 1 else 0 : ℕ) := by
    apply Int.ofNat_le.mp
    simpa [bit] using q
  omega

end CatLib.MoritaClassification.FourPivot
