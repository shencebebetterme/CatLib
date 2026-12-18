/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:57:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Power
public import CatLib.HopfAlgebra.QuantumDouble.UniversalRFactorizable
public import CatLib.HopfAlgebra.Quantum.DrinfeldConjugation

/-! # Twisted powers as powers of the Drinfeld element -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

/-- Normal coordinates with antipode on the dual generator. -/
def code : H ⊗[k] D ≃ₗ[k] B :=
  (TensorProduct.comm k H D) ≪≫ₗ
    TensorProduct.congr (dualCopAntipode k H) (LinearEquiv.refl k H) ≪≫ₗ
      reverseOrderedEquiv k H

theorem code_tmul (x : H) (p : D) :
    code k H (x ⊗ₜ[k] p) = antipode k (ofDual k H p) * ofAlgebra k H x := by
  simp [code]

theorem code_one : code k H 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, code_tmul, map_one (ofDual k H), map_one (ofAlgebra k H), antipode_one, one_mul]

theorem code_canonical : code k H (T) = U := by
  let b := Module.finBasis k H
  rw [canonical_eq_sum k H b, QuasitriangularStructure.drinfeldUnit_val]
  change _ = TwistedBy.leftAction (k := k) 1
    (Algebra.TensorProduct.comm k (B) (B) (universalR k H).val)
  rw [universalR_eq_sum k H b]
  simp only [map_sum, code_tmul, Algebra.TensorProduct.comm_tmul, TwistedBy.leftAction_tmul,
    mul_one]

theorem commute_shift (x : H) :
    (U) * ofAlgebra k H (shift k H x) = ofAlgebra k H x * (U) := by
  have h := (q).antipode_sq_conjugate (ofAlgebra k H (shift k H x))
  rw [antipode_ofAlgebra, antipode_ofAlgebra, shift_apply,
    HasBijectiveAntipode.antipode_inverse, HasBijectiveAntipode.antipode_inverse] at h
  rw [h, mul_assoc _ (q).drinfeldUnit.inv, (q).drinfeldUnit.inv_val, mul_one]
  rfl

theorem code_mul_tmul (z : H ⊗[k] D) (x : H) (p : D) :
    code k H (z * (x ⊗ₜ[k] p)) =
      antipode k (ofDual k H p) * code k H z * ofAlgebra k H x := by
  induction z with
  | add z w hz hw =>
    have e : (z+w) * (x ⊗ₜ[k] p) = z * (x ⊗ₜ[k] p) + w * (x ⊗ₜ[k] p) :=
      map_add (LinearMap.mulRight k (x ⊗ₜ[k] p)) z w
    rw [e, map_add, hz, hw, map_add, mul_add, add_mul]
  | tmul y r =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, code_tmul, code_tmul, map_mul (ofDual k H), map_mul (ofAlgebra k H),
      antipode_mul_antidistrib]
    simp only [mul_assoc]

theorem code_step (z : H ⊗[k] D) :
    code k H ((T) * TensorProduct.map (shift k H).toLinearMap LinearMap.id z) =
      code k H z * (U) := by
  induction z with
  | add z w hz hw =>
    have e (a b : H ⊗[k] D) : (T) * (a+b) = (T) * a + (T) * b :=
      map_add (LinearMap.mulLeft k (T)) a b
    rw [map_add, e, map_add, hz, hw, map_add, add_mul]
  | tmul x p =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, code_mul_tmul,
      code_canonical, mul_assoc, commute_shift, ← mul_assoc, code_tmul]

/-- Linear identification in every degree, including degree zero. -/
theorem code_power (n : ℕ) : code k H (tensorPower k H n) = (U) ^ n := by
  induction n with
  | zero => rw [tensorPower_zero, code_one, pow_zero]
  | succ n ih => rw [tensorPower_succ, code_step, ih, pow_succ]

/-- Theorem 2.5(2). -/
theorem drinfeld_iff (n : ℕ) : (U) ^ n = 1 ↔ power k H n = 1 := by
  rw [← tensorPower_iff, ← code_power, ← code_one k H, (code k H).injective.eq_iff]

/-- Zero denotes infinite exponent, following the convention of `orderOf`. -/
def exponent : ℕ := orderOf (U)

theorem dvd_iff (n : ℕ) : exponent k H ∣ n ↔ power k H n = 1 := by
  rw [exponent, orderOf_dvd_iff_pow_eq_one, drinfeld_iff]

theorem power_exponent : power k H (exponent k H) = 1 := (dvd_iff k H _).mp dvd_rfl

end CatLib.HopfExponent
