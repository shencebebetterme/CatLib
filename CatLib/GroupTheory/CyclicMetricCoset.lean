/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:53:16 +08:00
-/
module

public import CatLib.GroupTheory.CyclicMetricSubgroup

/-! # Cardinality and orders in the second branch of the cyclic metric model -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric

variable (N : ℕ) [NeZero N]

/-- The degrees in the `i`-th branch. -/
abbrev Fiber (i : ℕ) := {a : G N // a / label N i ∈ L N}

omit [NeZero N] in
def fiberEquiv (i : ℕ) : Fiber N i ≃ L N where
  toFun a := ⟨_,a.property⟩
  invFun x := ⟨x.val * label N i, by simp⟩
  left_inv a := Subtype.ext (div_mul_cancel _ _)
  right_inv x := Subtype.ext (mul_div_cancel_right _ _)

def fiberFin (i : ℕ) : Fiber N i ≃ Fin N :=
  (fiberEquiv N i).trans (Finite.equivFinOfCardEq (card_L N))

theorem second_iff (a : G N) :
    a / label N 2 ∈ L N ↔ ∃ k : ℕ, k < N ∧ a = degree N (2*N*(2*k+1)) := by
  have eq (k : ℕ) : degree N (2*N*(2*k+1)) = degree N (4*N) ^ k * label N 2 := by
    rw [← degree_mul, label, ← degree_add]
    congr 1
    ring
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (mem_L N _).mp h
    refine ⟨k, ?_, ?_⟩
    · have hlt : rep N (a / label N 2) < modulus N := ZMod.val_lt _
      rw [hk, ← mul_index] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    · rw [eq, ← degree_mul, ← hk, degree_rep, div_mul_cancel]
  · rintro ⟨k,_,rfl⟩
    rw [eq, mul_div_cancel_right, ← degree_mul, degree_mem_L]
    exact dvd_mul_right _ _

theorem second_order {r : ℕ} (hN : N = 2^r) (a : Fiber N 2) :
    orderOf a.val = 2*N := by
  obtain ⟨k,_,hk⟩ := (second_iff N _).mp a.property
  have ord : orderOf (degree N (2*N)) = 2*N :=
    order_degree N (by have := NeZero.pos N; positivity) (by unfold modulus; ring)
  rw [hk, degree_mul, Nat.Coprime.orderOf_pow, ord]
  rw [ord, hN, ← pow_succ']
  exact ((show Odd (2*k+1) from ⟨k,rfl⟩).coprime_two_left).pow_left _

theorem square_order {r : ℕ} (hN : N = 2^r) (a : Fiber N 2) :
    orderOf (a.val ^ 2) = N := by
  rw [orderOf_pow_of_dvd (by decide) (by rw [second_order N hN]; exact dvd_mul_right _ _),
    second_order N hN, Nat.mul_div_cancel_left _ (by decide)]

end CatLib.CyclicMetric
