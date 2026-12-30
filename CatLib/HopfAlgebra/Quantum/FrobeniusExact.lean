/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:00:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusProjection
public import CatLib.HopfAlgebra.Quantum.SmallNormal
public import CatLib.HopfAlgebra.Quantum.SmallCoinvariants
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # The small quantum group as Hopf kernel

Every positive or negative divided power has triangular coproduct,
with leading coefficient a unit of the small quantum group. The
Hopf kernel is therefore exactly the ordinary image.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Coalgebra TensorProduct HopfTriangular Finset
open scoped TensorProduct Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
local notation "S" => Specialized D
local notation "B" => small D

/-- Triangularity holds for every deformation parameter. -/
theorem small_hull : hull B = ⊤ := by
  let u (i : ι) : (B)ˣ := ⟨⟨_,torus_mem_small D i⟩, ⟨_,torusInv_mem_small D i⟩,
    Subtype.ext ((generator_relations D).inv_right i),
    Subtype.ext ((generator_relations D).inv_left i)⟩
  let A := HopfTriangular.stabilizer (hull B)
  have sat : Saturated B A.toSubmodule := stabilizer_saturated B
  have tor (i : ι) : specialize D (torus D i) ∈ A := by
    apply sat _ (u i)
    change specializedCoproduct D (specialize D (torus D i)) -
      specialize D (torus D i) ⊗ₜ[k] specialize D (torus D i) ∈ _
    rw [specializedCoproduct_torus, sub_self]
    exact zero_mem _
  have inv (i : ι) : specialize D (torusInv D i) ∈ A := by
    apply sat _ (u i)⁻¹
    change specializedCoproduct D (specialize D (torusInv D i)) -
      specialize D (torusInv D i) ⊗ₜ[k] specialize D (torusInv D i) ∈ _
    rw [specializedCoproduct_torusInv, sub_self]
    exact zero_mem _
  have gen (s : Half) (i : ι) (n : ℕ) : dp D s i n ∈ A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases s with
      | pos =>
        apply sat _ 1
        change specializedCoproduct D (dp D .pos i n) - 1 ⊗ₜ[k] dp D .pos i n ∈ _
        rw [coproduct_pos, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
        simp only [Nat.cast_zero, neg_zero, zero_mul, weight_zero, one_smul, dp_zero, pow_zero,
          one_mul, Nat.sub_zero, add_sub_cancel_right]
        apply Submodule.sum_mem
        intro r hr
        apply Submodule.smul_mem
        exact right_mem _ (A.mul_mem (A.pow_mem (tor i) _) (ih _ (by
          rw [mem_range] at hr
          omega)))
      | neg =>
        apply sat _ ((u i)⁻¹ ^ n)
        have val : ((((u i)⁻¹ ^ n : (B)ˣ) : B) : S) = specialize D (torusInv D i) ^ n := by
          rw [Units.val_pow_eq_pow_val, Subalgebra.coe_pow]
          rfl
        rw [val]
        change specializedCoproduct D (dp D .neg i n) - _ ∈ _
        rw [coproduct_neg, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
        simp only [Nat.cast_zero, neg_zero, zero_mul, weight_zero, one_smul, dp_zero, mul_one,
          Nat.sub_zero, add_sub_cancel_right]
        apply Submodule.sum_mem
        intro r hr
        apply Submodule.smul_mem
        exact right_mem _ (ih _ (by
          rw [mem_range] at hr
          omega))
  apply top_unique
  intro x hx
  clear hx
  suffices h : x ∈ A by simpa using (show x*1 ∈ hull B from h _ (one_mem_hull B))
  induction x using generator_induction D with
  | one => exact A.one_mem
  | smul r y hy => exact A.smul_mem hy r
  | add y z hy hz => exact A.add_mem hy hz
  | gen s i n y hy => exact A.mul_mem (gen s i n) hy
  | tor i y hy => exact A.mul_mem (tor i) hy
  | inv i y hy => exact A.mul_mem (inv i) hy

variable {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)
local notation "Fr" => frobeniusProjection D odd hl hp

include hedge in
theorem frobeniusProjection_coinvariant_iff (x : S) :
    Algebra.TensorProduct.map (AlgHom.id k S) (Fr).toAlgHom (comul x) = x ⊗ₜ[k] 1 ↔ x ∈ B := by
  refine coinvariant_iff (small_hopf D) (small_hull D) (Fr).toAlgHom
    (frobeniusProjection_surjective D odd hl hp)
    (fun _ h => frobeniusProjection_small D odd hl hp h) ?_ x
  intro y hy
  change Fr y = 0 at hy
  rw [frobeniusProjection_eq_zero, ← periodIdeal_one, ← reduce_eq_zero] at hy
  exact (reduce_one_eq_zero_iff_right D odd hl hp hedge y).mp hy

end CatLib.QuantumGroup.Lusztig
