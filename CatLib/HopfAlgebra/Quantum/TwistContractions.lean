/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:42:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedBialgebra
public import CatLib.HopfAlgebra.QuasiRep.Hopf

/-! # Contractions of the twist and its inverse with the antipode -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBy
open TensorProduct TensorLeg QuasiBialgebra HopfAlgebra Coalgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "S" => antipode k (A := H)
local notation "α" => Algebra.TensorProduct.assoc k k k H H H
local notation "Δ" => Bialgebra.comulAlgHom k H

/-- Contract the two legs as S(a) m b. -/
def leftAction (m : H) := contract ((LinearMap.mulRight k m).comp (S)) LinearMap.id

/-- Contract the two legs as a m S(b). -/
def rightAction (m : H) := contract (LinearMap.mulRight k m) (S)

@[simp] theorem leftAction_tmul (m a b : H) :
    leftAction (k := k) m (a ⊗ₜ[k] b) = (S) a * m * b := rfl

@[simp] theorem rightAction_tmul (m a b : H) :
    rightAction (k := k) m (a ⊗ₜ[k] b) = a * m * (S) b := rfl

@[simp] theorem leftAction_one (m : H) : leftAction (k := k) m 1 = m := by
  simp [Algebra.TensorProduct.one_def]

@[simp] theorem rightAction_one (m : H) : rightAction (k := k) m 1 = m := by
  simp [Algebra.TensorProduct.one_def]

theorem leftAction_add (m n : H) (z : T₂) :
    leftAction (m+n) z = leftAction m z + leftAction n z := by
  induction z with
  | tmul a b => simp [mul_add, add_mul]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem rightAction_add (m n : H) (z : T₂) :
    rightAction (m+n) z = rightAction m z + rightAction n z := by
  induction z with
  | tmul a b => simp [mul_add, add_mul]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem leftAction_mul (m : H) (z w : T₂) :
    leftAction m (z*w) = leftAction (leftAction m z) w := by
  induction z with
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, leftAction_add]
  | tmul a b =>
    induction w with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

theorem rightAction_mul (m : H) (z w : T₂) :
    rightAction m (z*w) = rightAction (rightAction m w) z := by
  induction w with
  | add x y hx hy => simp only [mul_add, map_add, hx, hy, rightAction_add]
  | tmul c d =>
    induction z with
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

@[simp] theorem leftAction_comul (a : H) :
    leftAction (1 : H) ((Δ) a) = algebraMap k H (counit (R := k) a) := by
  simp only [leftAction, LinearMap.mulRight_one, LinearMap.id_comp]
  exact mul_antipode_rTensor_comul_apply a

@[simp] theorem rightAction_comul (a : H) :
    rightAction (1 : H) ((Δ) a) = algebraMap k H (counit (R := k) a) := by
  simp only [rightAction, LinearMap.mulRight_one]
  exact mul_antipode_lTensor_comul_apply a

/-- Applying S ⊗ id ⊗ S to the first order of two coproducts. -/
theorem contract_SIS (z w : T₂) (b d : H) :
    contractThree (S) LinearMap.id (S) ((α) (z ⊗ₜ[k] d) * (b ⊗ₜ[k] w)) =
      (S) b * leftAction 1 z * rightAction 1 w * (S) d := by
  induction z with
  | add x y hx hy => simp only [add_tmul, map_add, add_mul, mul_add, hx, hy]
  | tmul x y =>
    induction w with
    | add p q hp hq => simp only [tmul_add, map_add, mul_add, add_mul, hp, hq]
    | tmul p q =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

/-- Applying id ⊗ S ⊗ id to the reverse order of two coproducts. -/
theorem contract_ISI (z w : T₂) (a d : H) :
    contractThree LinearMap.id (S) LinearMap.id ((a ⊗ₜ[k] z) * (α) (w ⊗ₜ[k] d)) =
      a * rightAction 1 w * leftAction 1 z * d := by
  induction z with
  | add x y hx hy => simp only [tmul_add, map_add, add_mul, mul_add, hx, hy]
  | tmul x y =>
    induction w with
    | add p q hp hq => simp only [add_tmul, map_add, mul_add, add_mul, hp, hq]
    | tmul p q =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

end CatLib.TwistedBy
