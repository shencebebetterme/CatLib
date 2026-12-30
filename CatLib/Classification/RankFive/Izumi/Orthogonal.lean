/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:28:00 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Quartic

/-! # Orthogonal changes of the multiplicity-six basis -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Harmonic
open Matrix Coeff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Intertwining for a tensor on two incoming and two outgoing lines. -/
def Keeps (U : Mat) (F : Four) : Prop :=
  ∀ i j k l, (∑ a, ∑ b, U i a * U j b * F a b k l) =
    ∑ a, ∑ b, F i j a b * (U a k * U b l)

variable {U : Mat}

theorem trace_part (orth : U * Uᵀ = 1) (x : ℂ) :
    Keeps U (fun i j k l => if i = j ∧ k = l then x else 0) := by
  intro i j k l
  have rev : Uᵀ * U = 1 := mul_eq_one_comm.mp orth
  have a : ∑ b, U i b * U j b = if i = j then 1 else 0 := by
    have q := congrFun (congrFun orth i) j
    rw [Matrix.mul_apply,Matrix.one_apply] at q
    exact q
  have b : ∑ a, U a k * U a l = if k = l then 1 else 0 := by
    have q := congrFun (congrFun rev k) l
    rw [Matrix.mul_apply,Matrix.one_apply] at q
    exact q
  simp only [ite_and,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    Finset.sum_ite_irrel,ite_true,Finset.sum_const_zero,← Finset.sum_mul,← Finset.mul_sum,a,b]
  split_ifs <;> simp_all

theorem direct_part (x : ℂ) :
    Keeps U (fun i j k l => if i = k ∧ j = l then x else 0) := by
  intro i j k l
  simp only [ite_and,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,Finset.sum_ite_irrel,ite_true,Finset.sum_const_zero]
  ring

/-- Intertwining is preserved by interchanging the two outgoing lines. -/
theorem Keeps.flip {F : Four} (h : Keeps U F) :
    Keeps U (fun i j k l => F i j l k) := by
  intro i j k l
  refine (h i j l k).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (mul_comm _ _)

theorem exchange_part (x : ℂ) :
    Keeps U (fun i j k l => if i = l ∧ j = k then x else 0) :=
  (direct_part (U := U) x).flip

theorem Keeps.add_iff {F G : Four} (h : Keeps U F) :
    Keeps U (fun i j k l => F i j k l + G i j k l) ↔ Keeps U G := by
  unfold Keeps at h
  simp only [Keeps,mul_add,add_mul,Finset.sum_add_distrib,h,add_right_inj]

theorem Keeps.add {F G : Four} (h : Keeps U F) (g : Keeps U G) :
    Keeps U (fun i j k l => F i j k l + G i j k l) := h.add_iff.mpr g

private theorem scalar (x : ℂ) :
    Keeps U (fun i j k l => x * quartic i j k l) ↔ x = 0 ∨ Sine U := by
  have f (a b c : ℂ) : a*b*(x*c) = x*(a*b*c) := mul_left_comm _ _ _
  have g (a b c : ℂ) : x*c*(a*b) = x*(c*(a*b)) := mul_assoc _ _ _
  by_cases z : x = 0
  · simp [z,Keeps]
  simp only [Keeps,Sine,f,g,← Finset.mul_sum,mul_right_inj' z,z,false_or]

theorem preserves_iff (orth : U * Uᵀ = 1) (n : ℕ) :
    Preserves U n ↔ amplitude n = 0 ∨ Sine U := by
  rw [← scalar]
  unfold Preserves
  simp only [entry]
  exact (((trace_part orth _).add (direct_part _)).add (exchange_part _)).add_iff

theorem harmonic_iff (orth : U * Uᵀ = 1) : Preserves U 1 ↔ Sine U := by
  rw [preserves_iff orth]
  exact or_iff_right amplitude_ne

theorem preserves_all (orth : U * Uᵀ = 1) (core : Preserves U 1) : ∀ n, Preserves U n :=
  fun n => (preserves_iff orth n).mpr (Or.inr ((harmonic_iff orth).mp core))

end CatLib.IzumiXu.Harmonic
