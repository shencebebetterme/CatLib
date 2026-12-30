/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:07:08 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusHighest
public import CatLib.HopfAlgebra.Quantum.IntegralIntertwiner
import CatLib.HopfAlgebra.Quantum.RootFactorLowering
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest

/-! # Detecting highest lines at a Frobenius order

The scalar on the period binomial, together with the ordinary toral
eigenvalue, determines all toral actions on a highest vector. In
particular the argument applies to a pair of highest vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type} [Field k] {D : Datum k ι}
    {a : ι → ℤ} {X : FiniteModuleRep k (Specialized D)} {x : X.V}
    (hx : Highest D X a x)
local notation "R" => X.ρ
local notation "T" => toralBinomial D

include hx

theorem Highest.straighten (i : ι) {m n : ℕ} (h : m ≤ n) :
    R (dp D .pos i m) (R (dp D .neg i n) x) =
      R (dp D .neg i (n-m)) (R (T i ((m : ℤ)-n) m) x) := by
  rw [← Module.End.mul_apply, ← map_mul, dp_straightening, min_eq_left h, map_sum,
    LinearMap.sum_apply, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self, dp_zero, mul_one, show 2*(m : ℤ)-m-n = m-n by omega,
      map_mul, Module.End.mul_apply]
  · intro j hj hj'
    rw [mem_range] at hj
    rw [map_mul, Module.End.mul_apply, hx.killed i _ (by omega), map_zero]

theorem Highest.diagonal (i : ι) (n : ℕ) :
    R (dp D .pos i n) (R (dp D .neg i n) x) = R (T i 0 n) x := by
  rw [hx.straighten i le_rfl, Nat.sub_self, dp_zero, map_one, Module.End.one_apply, sub_self]

private theorem scalar_shift (i : ι) (n : ℕ)
    (base : ∃ z : k, R (T i 0 (n+1)) x = z • x)
    (prev : ∀ c, ∃ z : k, R (T i c n) x = z • x)
    (c : ℤ) : ∃ z : k, R (T i c (n+1)) x = z • x := by
  have step (d : ℤ) : ∃ z : k, R (T i (d+1) (n+1)) x =
      weight (D.param i) (n+1) • R (T i d (n+1)) x + z • x := by
    obtain ⟨z,hz⟩ := prev d
    rw [toralBinomial_step, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      hz, map_smul, hx.weight.torusInv_apply, smul_smul, smul_smul]
    exact ⟨_,rfl⟩
  induction c with
  | zero => exact base
  | succ c hc =>
    obtain ⟨z,hz⟩ := hc
    obtain ⟨w,hw⟩ := step c
    rw [hw, hz, smul_smul, ← add_smul]
    exact ⟨_,rfl⟩
  | pred c hc =>
    obtain ⟨z,hz⟩ := hc
    obtain ⟨w,hw⟩ := step (-(c : ℤ)-1)
    rw [sub_add_cancel, hz, ← sub_eq_iff_eq_add, ← sub_smul] at hw
    exact ⟨_, (inv_smul_eq_iff₀ (show weight (D.param i) (n+1) ≠ 0 from
      Units.ne_zero _)).mpr hw |>.symm.trans (smul_smul _ _ _)⟩

variable [CharZero k] {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)

include odd hl hp in
omit hx in
private theorem choose_split (i : ι) {t : ℕ} (ht : 1 < t) (htl : t ≠ l) :
    ∃ m, 0 < m ∧ m < t ∧ quantumChoose (D.param i) t m ≠ 0 := by
  by_cases hr : t < l
  · exact ⟨1, one_pos, ht, by
      rw [choose_one]
      exact quantumInteger_ne_zero_of_lt_order (hp i) odd hl (by omega) hr⟩
  by_cases hd : l ∣ t
  · obtain ⟨n,e⟩ := hd
    refine ⟨l, by omega, by omega, ?_⟩
    rw [e, mul_comm, quantumChoose_mul_order (hp i) odd hl]
    exact Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at e; omega)
  refine ⟨t % l, Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd),
    (Nat.mod_lt t (by omega : 0 < l)).trans_le (by omega), ?_⟩
  have e := quantumChoose_residue (hp i) odd hl (t/l) (Nat.mod_lt t (by omega : 0 < l))
  rw [Nat.mod_add_div'] at e
  exact e ▸ one_ne_zero

include odd hl hp

theorem Highest.binomial_scalar (hperiod : ∀ i, ∃ z : k, R (T i 0 l) x = z • x)
    (i : ι) (c : ℤ) (t : ℕ) : ∃ z : k, R (T i c t) x = z • x := by
  induction t using Nat.strong_induction_on generalizing c with
  | h t ih =>
    cases t with
    | zero => exact ⟨1,by simp⟩
    | succ n =>
      apply scalar_shift hx i n _ (fun c => ih n (by omega) c)
      by_cases h : n + 1 = l
      · rw [h]; exact hperiod i
      by_cases h₁ : n + 1 = 1
      · rw [h₁, RootFactor.toralBinomial_one]
        exact ⟨_, hx.weight.factor D i _⟩
      obtain ⟨m,hm,ht,ne⟩ := choose_split odd hl hp i (by omega : 1 < n+1) h
      obtain ⟨b,hb⟩ := ih m ht ((m : ℤ)-(n+1 : ℕ))
      obtain ⟨d,hd⟩ := ih (n+1-m) (by omega) 0
      let u := quantumChoose (D.param i) (n+1) m
      have ep : dp D .pos i (n+1-m) * dp D .pos i m = u • dp D .pos i (n+1) := by
        rw [dp_mul, Nat.sub_add_cancel ht.le, choose_symm _ ht.le]
      refine ⟨u⁻¹ * (b*d), ?_⟩
      rw [mul_smul, eq_inv_smul_iff₀ ne, ← hx.diagonal, ← LinearMap.smul_apply,
        ← map_smul, ← ep, map_mul, Module.End.mul_apply, hx.straighten i ht.le,
        hb, map_smul, map_smul, hx.diagonal, hd, mul_smul]

end CatLib.QuantumGroup.Lusztig
