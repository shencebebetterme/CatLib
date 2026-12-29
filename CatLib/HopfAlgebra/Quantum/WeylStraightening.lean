/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:42:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylOperator

/-! # Straightening the two orders of the quantum reflection

At an integral weight, straightening pairs of divided powers whose
orders differ by the simple coordinate gives the same operator in
either order. Offsetting the difference by `n` yields the finite
Gaussian convolution of order `n`.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} {x : X.obj.V} {a : ι → ℤ}

/-- The reflected upper index, including all negative integers. -/
theorem IntegralWeight.binomial_reflected (hx : X.IntegralWeight a x) (i : ι) (n t : ℕ) :
    X.obj.ρ (toralBinomial D i (t-1-n-a i) t) x =
      ((-1 : k)^t * quantumChoose (D.param i) n t) • x := by
  induction n generalizing t with
  | zero =>
    cases t with
    | zero => simp
    | succ t =>
      rw [hx.binomial i _ t _ (by omega),
        quantumChoose_eq_zero _ (Nat.lt_succ_self _), quantumChoose_eq_zero _ (Nat.succ_pos _),
        mul_zero]
  | succ n ih =>
    cases t with
    | zero => simp
    | succ t =>
      let c := (t : ℤ)-1-n-a i
      have h := toralBinomial_step D i c t
      have e := congrArg (fun z => X.obj.ρ z x) h
      rw [show c+1 = ((t+1 : ℕ) : ℤ)-1-n-a i by unfold c; omega, ih, map_add,
        LinearMap.add_apply, map_smul X.obj.ρ, map_smul X.obj.ρ, LinearMap.smul_apply,
        LinearMap.smul_apply, map_mul, Module.End.mul_apply, ih, map_smul,
        (X.hasWeight_of_proj hx.proj).torusInv_apply, smul_comm ((_ : k) * _),
        smul_smul, ← weight_add, show (t : ℤ)-c + -a i = n+1 by unfold c; omega,
        smul_smul] at e
      rw [show ((t+1 : ℕ) : ℤ)-1-((n+1 : ℕ) : ℤ)-a i = c by unfold c; omega]
      apply smul_right_injective _ (show weight (D.param i) (t+1) ≠ 0 from Units.ne_zero _)
      dsimp only
      rw [eq_sub_iff_add_eq.mpr e.symm, ← sub_smul, smul_smul, quantumChoose_succ,
        pow_succ, mul_left_comm (weight (D.param i) (t+1)), mul_add (weight (D.param i) (t+1)),
        ← mul_assoc (weight (D.param i) (t+1)), ← mul_assoc (weight (D.param i) (t+1)),
        ← weight_add, add_neg_cancel, weight_zero]
      congr 1
      have hh := weight_add (D.param i) ((t : ℤ)+1) ((n : ℤ)-t)
      rw [show (t : ℤ)+1+(n-t) = n+1 by omega] at hh
      rw [hh]
      ring

namespace Weyl
variable (X : WeightModule D) (i : ι)

/-- The two orderings of the pair of divided powers with lowering
order `d+t` and raising order `t`. Negative orders give zero. -/
def block (s : Half) (d : ℤ) (t : ℕ) (x : X.obj.V) : X.obj.V :=
  if 0 ≤ d+t then
    match s with
    | .pos => X.obj.ρ (dp D .neg i (d+t).toNat) (X.obj.ρ (dp D .pos i t) x)
    | .neg => X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i (d+t).toNat) x)
  else 0

variable {X i} {x : X.obj.V}

private theorem opposite_action (hx : X.IntegralWeight a x) (t u n : ℕ)
    (hn : (u : ℤ) - t = a i + n) :
    X.obj.ρ (dp D .neg i u) (X.obj.ρ (dp D .pos i t) x) =
      ∑ j ∈ range (min t u + 1), quantumChoose (D.param i) n j •
        X.obj.ρ (dp D .pos i (t-j)) (X.obj.ρ (dp D .neg i (u-j)) x) := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening_opposite, min_comm,
    map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have e : (u : ℤ)+t-j-1 = (j : ℤ)-1-n-(a + displacement D .neg i (u-j)) i := by
    simp only [Pi.add_apply, displacement, D.diag]; omega
  rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, map_mul,
    Module.End.mul_apply, e, (hx.shift .neg i (u-j)).binomial_reflected,
    show (-1 : Specialized D)^j = (-1 : k)^j • (1 : Specialized D) by
      rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one],
    map_smul X.obj.ρ, LinearMap.smul_apply, map_one, Module.End.one_apply, smul_smul,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, map_smul]

private theorem direct_action (hx : X.IntegralWeight a x) (t u n : ℕ)
    (hn : (u : ℤ) - t = a i - n) :
    X.obj.ρ (dp D .pos i t) (X.obj.ρ (dp D .neg i u) x) =
      ∑ j ∈ range (min t u + 1), quantumChoose (D.param i) n j •
        X.obj.ρ (dp D .neg i (u-j)) (X.obj.ρ (dp D .pos i (t-j)) x) := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
    (hx.shift .pos i (t-j)).binomial i _ n _ (by
      simp only [Pi.add_apply, displacement, D.diag]; omega), map_smul]

def flip : Half → Half
  | .pos => .neg
  | .neg => .pos

/-- The change of order with a nonnegative offset in either direction. -/
theorem straighten (hx : X.IntegralWeight a x) (s : Half) (d : ℤ) (n t : ℕ)
    (hd : d = match s with | .pos => a i + n | .neg => a i - n) :
    block X i s d t x =
      ∑ j ∈ range (n+1), if j ≤ t then quantumChoose (D.param i) n j •
        block X i (flip s) d (t-j) x else 0 := by
  by_cases hp : 0 ≤ d+t
  · let u := (d+t).toNat
    have hu : (u : ℤ) = d+t := Int.toNat_of_nonneg hp
    let f (j : ℕ) := if j ≤ t then quantumChoose (D.param i) n j •
      block X i (flip s) d (t-j) x else 0
    have e : ∑ j ∈ range (min t u + 1), f j = ∑ j ∈ range (n+1), f j := by
      rcases le_total (min t u) n with h | h
      · refine sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj => ?_
        rw [mem_range] at hj
        unfold f
        split
        · rw [block.eq_def, ite_eq_right (by omega), smul_zero]
        · rfl
      · symm
        refine sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj => ?_
        rw [mem_range] at hj
        unfold f
        simp [quantumChoose_eq_zero (D.param i) (by omega : n < j)]
    refine Eq.trans ?_ e
    rw [block.eq_def, ite_eq_left hp]
    cases s with
    | pos =>
      rw [opposite_action hx t u n (by change d = a i + n at hd; omega)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      unfold f
      rw [ite_eq_left (by omega), block.eq_def, ite_eq_left (by omega),
        show (d+((t-j : ℕ) : ℤ)).toNat = u-j by omega]
      rfl
    | neg =>
      rw [direct_action hx t u n (by change d = a i - n at hd; omega)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      unfold f
      rw [ite_eq_left (by omega), block.eq_def, ite_eq_left (by omega),
        show (d+((t-j : ℕ) : ℤ)).toNat = u-j by omega]
      rfl
  · rw [block.eq_def, ite_eq_right hp]
    symm
    refine sum_eq_zero fun j _ => ?_
    split
    · rw [block.eq_def, ite_eq_right (by omega), smul_zero]
    · rfl

theorem block_eq (hx : X.IntegralWeight a x) (i : ι) (t : ℕ) :
    block X i .pos (a i) t x = block X i .neg (a i) t x := by
  simpa [flip] using straighten hx .pos (a i) 0 t (by simp)

end Weyl
end CatLib.QuantumGroup.Lusztig.WeightModule
