/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:42:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallAugmentation
public import CatLib.HopfAlgebra.Adjoint.Laws
import CatLib.HopfAlgebra.Antipode

/-! # Normality of the small quantum group

In a divided coproduct the endpoint carrying the high divided power
in the second factor drops out after subtracting the action on the unit.
The other endpoint is governed by the commutator theorem. Bijectivity
of the antipode then transfers left normality to the right.
-/

@[expose] public section
noncomputable section
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct Coalgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Hopf
variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- Right adjoint action, written as a sum-independent contraction. -/
def adjointRight (k : Type*) [Field k] [HopfAlgebra k A] (x y : A) : A :=
  LinearMap.mul' k A (TensorProduct.map (antipode k) (LinearMap.mulLeft k y) (comul x))

theorem adjointRight_antipode (x y : A) :
    adjointRight k (antipode k x) (antipode k y) = antipode k (adjoint k x y) := by
  rw [adjointRight, comul_antipode_eq_sum (ℛ k x).index (ℛ k x).left (ℛ k x).right (ℛ k x).eq.symm,
    adjoint_eq_sum]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.mul'_apply,
    antipode_mul_antidistrib, mul_assoc]

theorem adjoint_mem_subalgebra {B : Subalgebra k A} (h : IsHopfSubalgebra B)
    {x y : A} (hx : x ∈ B) (hy : y ∈ B) : adjoint k x y ∈ B := by
  obtain ⟨t,ht⟩ := h.comul_mem x hx
  change Algebra.TensorProduct.map B.val B.val t = comul x at ht
  rw [adjoint_apply, ← ht]
  clear ht
  induction t with
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, adjointAux_tmul]
    exact B.mul_mem (B.mul_mem a.property hy) (h.antipode_mem _ b.property)
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb

end Hopf

namespace CatLib.QuantumGroup.Lusztig
open Hopf
variable {k ι : Type*} [Field k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)
local notation "S" => Specialized D

include hp in
theorem torusInv_period_commute (i : ι) {y : S} (hy : y ∈ small D) :
    Commute (specialize D (torusInv D i) ^ l) y := by
  obtain ⟨x,rfl⟩ := hy
  have a : fromOrdinary D (Kinv D i) = specialize D (torusInv D i) :=
    fromOrdinary_gen D (.Kinv i)
  rw [← a, ← map_pow]
  suffices Commute (Kinv D i ^ l) x from this.map (fromOrdinary D)
  have aux (z : ℤ) (b : U D) (hb : Kinv D i * b = weight (D.param i) z • (b * Kinv D i)) :
      Commute (Kinv D i ^ l) b := by
    have e (n : ℕ) : Kinv D i ^ n * b = weight (D.param i) (n*z) • (b * Kinv D i ^ n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_assoc, hb, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
          smul_smul, ← weight_add, Nat.cast_succ, add_mul, one_mul, add_comm z, mul_assoc]
    rw [Commute, SemiconjBy, e, period_weight D hp, one_smul]
  induction ((adjoin_range_gen D).ge ⟨⟩ : x ∈ Algebra.adjoin k (Set.range (gen D)))
      using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    cases a with
    | E j =>
      have he := Kinv_mul_E D i j
      rw [Datum.w_inv, weight_inv] at he
      exact aux _ _ he
    | F j => exact aux _ _ (Kinv_mul_F D i j)
    | K j => exact (show Commute _ _ from Kinv_mul_K_other D i j).pow_left l
    | Kinv j => exact (show Commute _ _ from torus_inv D i j).pow_left l
  | algebraMap r => exact (Algebra.commutes _ _).symm
  | add _ _ _ _ hx hy => exact hx.add_right hy
  | mul _ _ _ _ hx hy => exact hx.mul_right hy

variable [CharZero k]
include odd hl hp hedge

private theorem period_adjoint_small (s : Half) (i : ι) {y : S} (hy : y ∈ small D) :
    adjoint k (dp D s i l) y ∈ small D := by
  let d : S ⊗[k] S →ₗ[k] S := adjointAux k y - LinearMap.mulLeft k y ∘ₗ adjointAux k 1
  have dt (a b : S) : d (a ⊗ₜ[k] b) = (a*y-y*a) * antipode k b := by
    simp only [d, LinearMap.sub_apply, LinearMap.comp_apply, adjointAux_tmul,
      LinearMap.mulLeft_apply, mul_one, sub_mul, mul_assoc]
  have dm {a b : S} (hc : a*y-y*a ∈ small D) (hb : b ∈ small D) :
      d (a ⊗ₜ[k] b) ∈ small D := by
    rw [dt]
    exact mul_mem hc ((small_hopf D).antipode_mem _ hb)
  have e : d (comul (dp D s i l)) = adjoint k (dp D s i l) y := by
    rw [show d (comul (dp D s i l)) = adjoint k (dp D s i l) y -
      y * adjoint k (dp D s i l) 1 from rfl, adjoint_one_right,
      show counit (R := k) (dp D s i l) = 0 from
        (counit_dp D s i l).trans (ite_eq_right (by omega)), map_zero, mul_zero, sub_zero]
  rw [← e]
  change d (specializedCoproduct D (dp D s i l)) ∈ small D
  cases s with
  | pos =>
    rw [coproduct_pos, map_sum]
    refine (small D).sum_mem fun p h => ?_
    rw [Finset.mem_antidiagonal] at h
    rw [map_smul]
    apply (small D).smul_mem
    by_cases h0 : p.1 = 0
    · rw [h0, dp_zero, dt, one_mul, mul_one, sub_self, zero_mul]
      exact zero_mem _
    apply dm _ (mul_mem (pow_mem (torus_mem_small D i) _) (dp_mem_small D odd hl _ i (hp i)
      (by omega)))
    by_cases ht : p.1 = l
    · rw [ht]; exact period_commutator_small D odd hl hp hedge _ _ hy
    have a := dp_mem_small D odd hl .pos i (hp i) (show p.1 < l by omega)
    exact sub_mem (mul_mem a hy) (mul_mem hy a)
  | neg =>
    rw [coproduct_neg, map_sum]
    refine (small D).sum_mem fun p h => ?_
    rw [Finset.mem_antidiagonal] at h
    rw [map_smul]
    apply (small D).smul_mem
    by_cases h0 : p.1 = 0
    · rw [h0, dp_zero, mul_one, dt, show p.2 = l by omega,
        (torusInv_period_commute D hp i hy).eq, sub_self, zero_mul]
      exact zero_mem _
    apply dm _ (dp_mem_small D odd hl _ i (hp i) (by omega))
    by_cases ht : p.1 = l
    · rw [ht, show p.2 = 0 by omega, pow_zero, one_mul]
      exact period_commutator_small D odd hl hp hedge _ _ hy
    have a := mul_mem (pow_mem (torusInv_mem_small D i) p.2)
      (dp_mem_small D odd hl .neg i (hp i) (show p.1 < l by omega))
    exact sub_mem (mul_mem a hy) (mul_mem hy a)

/-- The two Hopf adjoint actions preserve the ordinary image. -/
theorem small_normal (x : S) {y : S} (hy : y ∈ small D) :
    adjoint k x y ∈ small D ∧ adjointRight k x y ∈ small D := by
  have left (a : S) (b : S) (hb : b ∈ small D) : adjoint k a b ∈ small D := by
    induction a using period_induction D odd hl hp generalizing b with
    | base a ha => exact adjoint_mem_subalgebra (small_hopf D) ha hb
    | period s i => exact period_adjoint_small D odd hl hp hedge s i hb
    | smul c a ha =>
      rw [map_smul, LinearMap.smul_apply]
      exact (small D).smul_mem (ha b hb) _
    | add a a' ha ha' =>
      rw [map_add, LinearMap.add_apply]
      exact add_mem (ha b hb) (ha' b hb)
    | mul a a' ha ha' =>
      rw [adjoint_mul_left]
      exact ha _ (ha' b hb)
  refine ⟨left x y hy, ?_⟩
  obtain ⟨a,rfl⟩ := (hasBijectiveAntipode D).2 x
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨z,rfl⟩ := (QuantumGroup.hasBijectiveAntipode D).2 b
  change adjointRight k (antipode k a) (fromOrdinary D (antipode k z)) ∈ small D
  rw [← antipode_fromOrdinary, adjointRight_antipode]
  exact (small_hopf D).antipode_mem _ (left _ _ ⟨z,rfl⟩)

end CatLib.QuantumGroup.Lusztig
