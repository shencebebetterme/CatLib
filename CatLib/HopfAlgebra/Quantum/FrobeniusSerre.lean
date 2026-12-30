/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:46:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusQuotient
import CatLib.HopfAlgebra.Quantum.HigherSerre

/-! # Classical Serre relations in the Frobenius quotient

In the higher Serre relation at the scaled index only multiples of the
order survive projection. CatLib's ordinary Serre polynomial at parameter
one identifies the remaining sum with the classical iterated bracket.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Finset
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k]

theorem quantumChoose_unit (n r : ℕ) : quantumChoose (1 : kˣ) n r = (n.choose r : k) := by
  induction n generalizing r with
  | zero => cases r <;> simp [quantumChoose]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r => simp [quantumChoose_succ, ih, weight, Nat.choose, add_comm]

theorem adString_unit {A : Type*} [Ring A] [Algebra k A] (z : ℤ) (x y : A) (n : ℕ) :
    adString (1 : kˣ) z x y n = (fun a => ⁅x,a⁆)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adString_succ, ih, Function.iterate_succ_apply']
    simp [bracket, weight, Ring.lie_def]

namespace Lusztig
variable [CharZero k] (D : Datum k ι) {l : ℕ} (odd : Odd l) (hl : 1 < l)
    (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "π" => reduce D 1
local notation "Q" => Reduced D 1

include odd hl hp

theorem reduce_one_dp_mul (s : Half) (i : ι) (n : ℕ) :
    π (dp D s i (n*l)) = (n.factorial : k)⁻¹ • (π (dp D s i l))^n := by
  rw [reduce_one_dp D odd hl hp _ _ (n*l), ite_eq_left (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (by omega : 0 < l)]

private theorem serre_sum (s : Half) {i j : ι} (hij : i ≠ j) :
    let N := D.mult i j + 1
    ∑ b ∈ range (N+1), (-1 : k)^b • (π (dp D s i ((N-b)*l)) * π (dp D s j l) *
      π (dp D s i (b*l))) = 0 := by
  let N := D.mult i j + 1
  have bound : l * D.mult i j < N * l := by
    rw [mul_comm l, show N = _ + 1 from rfl, Nat.succ_mul]
    omega
  have e := congrArg (π) (higherSerre D s hij l (N*l) bound)
  rw [higherAdjoint, map_sum, map_zero] at e
  refine Eq.trans ?_ e
  have hpos : 0 < l := by omega
  have aux (b : ℕ) (hn : π ((-weight (D.param i)
        (↑(l * D.mult i j) - ↑(N*l) + 1)) ^ b •
        (dp D s i (N*l-b) * dp D s j l * dp D s i b)) ≠ 0) : l ∣ b := by
      by_contra ne
      apply hn
      rw [map_smul, map_mul, reduce_one_dp D odd hl hp s i b, ite_eq_right ne, mul_zero,
        smul_zero]
  have h (b : ℕ) (z : ℤ) : (-weight (D.param i) z) ^ (b*l) = (-1 : k)^b := by
      rw [mul_comm, pow_mul, neg_pow, odd.neg_one_pow, weight_eq, ← zpow_natCast _ l,
        ← zpow_mul, mul_comm z, zpow_mul, zpow_natCast, (IsPrimitiveRoot.coe_units_iff.mpr (hp i)).pow_eq_one,
        one_zpow, mul_one]
  symm
  refine sum_bij_ne_zero (fun b _ _ => b / l) ?_ ?_ ?_ ?_
  · intro b hb _
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp hb))).trans_eq (Nat.mul_div_cancel _ hpos)))
  · intro b _ hb c _ hc e
    exact (Nat.div_mul_cancel (aux b hb)).symm.trans
      ((congrArg (· * l) e).trans (Nat.div_mul_cancel (aux c hc)))
  · intro b hb hn
    refine ⟨b*l, mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right _
      (Nat.le_of_lt_succ (mem_range.mp hb)))), ?_, Nat.mul_div_cancel _ hpos⟩
    intro hzero
    apply hn
    rw [map_smul, map_mul, map_mul, h, ← Nat.sub_mul] at hzero
    exact hzero
  · intro b _ hn
    have hd := aux b hn
    obtain ⟨b,rfl⟩ := hd
    rw [mul_comm l b, Nat.mul_div_cancel _ hpos]
    rw [map_smul, map_mul, map_mul, h, Nat.sub_mul]

theorem reduce_serre (s : Half) {i j : ι} (hij : i ≠ j) :
    serre (1 : kˣ) (D.mult i j) (π (dp D s i l)) (π (dp D s j l)) = 0 := by
  let N := D.mult i j + 1
  have e := congrArg ((N.factorial : k) • ·) (serre_sum D odd hl hp s hij)
  rw [smul_zero, Finset.smul_sum] at e
  rw [serre_expansion]
  refine Eq.trans (sum_congr rfl fun b hb => ?_) e
  have hb' : b ≤ N := Nat.le_of_lt_succ (mem_range.mp hb)
  rw [reduce_one_dp_mul D odd hl hp _ _ (N-b), reduce_one_dp_mul D odd hl hp _ _ b,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul,
    quantumChoose_unit, Nat.cast_choose k hb']
  congr 1
  ring

theorem reduce_iterate_lie (s : Half) (i j : ι) :
    (fun z => ⁅π (dp D s i l), z⁆)^[(-D.A i j).toNat] ⁅π (dp D s i l),π (dp D s j l)⁆ = 0 := by
  by_cases hij : i = j
  · subst j; rw [D.diag, show (-2 : ℤ).toNat = 0 from rfl, Function.iterate_zero_apply, lie_self]
  have e := reduce_serre D odd hl hp s hij
  rw [serre, adString_unit, Function.iterate_succ_apply] at e
  exact e

end Lusztig
end CatLib.QuantumGroup
