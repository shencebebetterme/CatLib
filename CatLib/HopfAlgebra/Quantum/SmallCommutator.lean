/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:37:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Small
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest
import CatLib.HopfAlgebra.Quantum.HigherSerre

/-! # Commutators with the small quantum group

Use the higher Serre identity in degree ℓ. Its first and last terms
form the commutator, and every intermediate divided power has degree
less than ℓ. The mixed commutators use rank-one straightening.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "S" => Specialized D

private theorem toral_one_mem_small (i : ι) (c : ℤ) : toralBinomial D i c 1 ∈ small D := by
  have h (d : ℤ) := toralBinomial_step D i d 0
  simp only [toralBinomial_zero, mul_one] at h
  induction c with
  | zero =>
    have e := dp_straightening D i 1 1
    rw [min_self, sum_range_succ, sum_range_one, Nat.sub_self, dp_zero, dp_zero, one_mul,
      mul_one, toralBinomial_zero, mul_one, Nat.sub_zero] at e
    norm_num only [Nat.cast_one, show (2:ℤ)*1-1-1 = 0 by decide] at e
    rw [← sub_eq_iff_eq_add'.mpr e]
    exact sub_mem (mul_mem (dp_one_mem_small D _ _) (dp_one_mem_small D _ _))
      (mul_mem (dp_one_mem_small D _ _) (dp_one_mem_small D _ _))
  | succ c hc =>
    rw [h]
    exact add_mem ((small D).smul_mem hc _) ((small D).smul_mem (torusInv_mem_small D i) _)
  | pred c hc =>
    have e := h (-(c : ℤ)-1)
    rw [sub_add_cancel] at e
    have a := sub_mem hc ((small D).smul_mem (torusInv_mem_small D i) (weight (D.param i)
      ((0 : ℕ) - (-(c : ℤ)-1))))
    rw [e, add_sub_cancel_right] at a
    have b := (small D).smul_mem a (weight (D.param i) (-(↑(0:ℕ) + 1 : ℤ)))
    rwa [smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul] at b

variable {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)

include hp in
theorem period_weight (i : ι) (z : ℤ) : weight (D.param i) (l * z) = 1 := by
  rw [weight, zpow_mul, zpow_natCast, (hp i).pow_eq_one, one_zpow, Units.val_one]

include odd hl hp

private theorem mixed_commutator_small (i : ι) :
    dp D .pos i l * dp D .neg i 1 - dp D .neg i 1 * dp D .pos i l ∈ small D ∧
    dp D .neg i l * dp D .pos i 1 - dp D .pos i 1 * dp D .neg i l ∈ small D := by
  have h (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ l) (hb' : b ≤ l)
      (hm : min a b = 1) :
      dp D .pos i a * dp D .neg i b - dp D .neg i b * dp D .pos i a ∈ small D := by
    rw [dp_straightening, hm, sum_range_succ, sum_range_one, Nat.sub_zero, Nat.sub_zero,
      toralBinomial_zero, mul_one, add_sub_cancel_left]
    exact mul_mem (mul_mem (dp_mem_small D odd hl .neg i (hp i) (by omega))
      (toral_one_mem_small D i _)) (dp_mem_small D odd hl .pos i (hp i) (by omega))
  refine ⟨h l 1 (by omega) one_pos le_rfl hl.le (min_eq_right hl.le), ?_⟩
  rw [← neg_sub]
  exact neg_mem (h 1 l one_pos (by omega) hl.le le_rfl (min_eq_left hl.le))

include hedge

private theorem same_commutator_small (s : Half) (i j : ι) :
    dp D s i l * dp D s j 1 - dp D s j 1 * dp D s i l ∈ small D := by
  by_cases hij : i = j
  · subst j
    have hc : Commute (dp D s i l) (dp D s i 1) := by
      rw [Commute, SemiconjBy, dp, dp, ← map_mul, ← map_mul]
      apply congrArg (specialize D)
      apply Subtype.ext
      change divided D s i l * divided D s i 1 = divided D s i 1 * divided D s i l
      rw [divided_one, divided, smul_mul_assoc, mul_smul_comm, (Commute.refl _).pow_left l |>.eq]
    rw [hc.eq, sub_self]
    exact zero_mem _
  have e := higherSerre D s hij 1 l (by rw [one_mul]; exact hedge i j hij)
  obtain ⟨n,rfl⟩ : ∃ n, l = n+1 := ⟨l-1, by omega⟩
  have hlast (z : ℤ) : (-weight (D.param i) z)^(n+1) = -1 := by
    rw [neg_pow, odd.neg_one_pow, weight_eq, ← zpow_natCast, ← zpow_mul, mul_comm z,
      ← weight_eq, period_weight D hp, mul_one]
  rw [higherAdjoint, sum_range_succ, sum_range_succ', hlast, pow_zero, one_smul,
    Nat.sub_zero, Nat.sub_self, dp_zero, mul_one, one_mul, one_mul, neg_one_smul,
    add_assoc, ← sub_eq_add_neg] at e
  rw [eq_neg_of_add_eq_zero_right e]
  refine neg_mem ((small D).sum_mem fun b hb => (small D).smul_mem ?_ _)
  rw [mem_range] at hb
  exact mul_mem (mul_mem (dp_mem_small D odd hl s i (hp i) (by omega))
    (dp_one_mem_small D s j)) (dp_mem_small D odd hl s i (hp i) (by omega))

theorem period_commutator_small (s : Half) (i : ι) {y : S} (hy : y ∈ small D) :
    dp D s i l * y - y * dp D s i l ∈ small D := by
  have gen (a : Generator ι) :
      dp D s i l * generator D a - generator D a * dp D s i l ∈ small D := by
    cases a with
    | K j =>
      change dp D s i l * specialize D (torus D j) - specialize D (torus D j) * _ ∈ small D
      rw [torus_dp, displacement.eq_def, period_weight D hp, one_smul, sub_self]
      exact zero_mem _
    | Kinv j =>
      change dp D s i l * specialize D (torusInv D j) - specialize D (torusInv D j) * _ ∈ small D
      rw [dp_torusInv, displacement.eq_def, period_weight D hp, one_smul, sub_self]
      exact zero_mem _
    | E j =>
      change dp D s i l * dp D .pos j 1 - dp D .pos j 1 * _ ∈ small D
      cases s
      · exact same_commutator_small D odd hl hp hedge _ _ _
      by_cases h : j = i
      · subst j; exact (mixed_commutator_small D odd hl hp i).2
      rw [dp_cross D h, sub_self]
      exact zero_mem _
    | F j =>
      change dp D s i l * dp D .neg j 1 - dp D .neg j 1 * _ ∈ small D
      cases s
      · by_cases h : i = j
        · subst j; exact (mixed_commutator_small D odd hl hp i).1
        rw [dp_cross D h, sub_self]
        exact zero_mem _
      exact same_commutator_small D odd hl hp hedge _ _ _
  obtain ⟨x,rfl⟩ := hy
  change dp D s i l * fromOrdinary D x - fromOrdinary D x * dp D s i l ∈ small D
  induction ((adjoin_range_gen D).ge ⟨⟩ : x ∈ Algebra.adjoin k (Set.range (QuantumGroup.gen D)))
      using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [fromOrdinary_gen]
    exact gen a
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.commutes, sub_self]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    have h := add_mem ((small D).mul_mem hx (show fromOrdinary D y ∈ small D from ⟨y,rfl⟩))
      ((small D).mul_mem (show fromOrdinary D x ∈ small D from ⟨x,rfl⟩) hy)
    simpa only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel] using h

end CatLib.QuantumGroup.Lusztig
