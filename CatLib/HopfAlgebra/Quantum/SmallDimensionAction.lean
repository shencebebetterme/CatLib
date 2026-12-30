/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:17:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallDimensionPairing

/-! # Moving the two contractions through the ordinary generators -/

public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Vacuum
open Coalgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k ι B : Type*} [Field k]

section
variable [Ring B] [Bialgebra k B] {Φ : B ⊗[k] B →ₗ[k] B} {f : B → k}
    {t z : B} {r : k}

private theorem move_right (h : ∀ x y, Φ (x ⊗ₜ[k] y) = f y • x)
    (e : comul (R := k) z = z ⊗ₜ[k] t + 1 ⊗ₜ[k] z)
    (kill : ∀ u, f (u * z) = 0) (eigen : ∀ u, f (u * t) = r * f u) (u : B) :
    Φ (comul (R := k) (u*z)) = r • (Φ (comul u) * z) := by
  rw [Bialgebra.comul_mul, e]
  induction (comul (R := k) u) using TensorProduct.inductionOn with
  | tmul x y =>
    rw [mul_add, map_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, h, h, kill, zero_smul, add_zero,
      eigen, h, smul_mul_assoc, smul_smul]
  | add x y a b => rw [add_mul, map_add, a, b, map_add, add_mul, smul_add]

private theorem move_left (h : ∀ x y, Φ (x ⊗ₜ[k] y) = f x • y)
    (e : comul (R := k) z = z ⊗ₜ[k] 1 + t ⊗ₜ[k] z)
    (kill : ∀ u, f (z * u) = 0) (eigen : ∀ u, f (t * u) = r * f u) (u : B) :
    Φ (comul (R := k) (z*u)) = r • (z * Φ (comul u)) := by
  rw [Bialgebra.comul_mul, e]
  induction (comul (R := k) u) using TensorProduct.inductionOn with
  | tmul x y =>
    rw [add_mul, map_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, h, h, kill, zero_smul, zero_add,
      eigen, h, mul_smul_comm, smul_smul]
  | add x y a b => rw [mul_add, map_add, a, b, map_add, mul_add, smul_add]

private theorem move_neg (h : ∀ x y, Φ (x ⊗ₜ[k] y) = f y • x)
    (e : comul (R := k) z = z ⊗ₜ[k] 1 + t ⊗ₜ[k] z)
    (kill : ∀ u, f (z * u) = 0) (u : B) :
    Φ (comul (R := k) (z*u)) = z * Φ (comul u) := by
  rw [Bialgebra.comul_mul, e]
  induction (comul (R := k) u) using TensorProduct.inductionOn with
  | tmul x y =>
    rw [add_mul, map_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, h, h, kill, zero_smul, add_zero,
      one_mul, h, mul_smul_comm]
  | add x y a b => rw [mul_add, map_add, a, b, map_add, mul_add]

private theorem move_torus (h : ∀ x y, Φ ((x*z) ⊗ₜ[k] (y*z)) = r • (Φ (x ⊗ₜ[k] y) * z))
    (e : IsGroupLikeElem k z) (u : B) :
    Φ (comul (R := k) (u*z)) = r • (Φ (comul u) * z) := by
  rw [Bialgebra.comul_mul, e.comul_eq_tmul_self]
  induction (comul (R := k) u) using TensorProduct.inductionOn with
  | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, h]
  | add x y a b => rw [add_mul, map_add, a, b, map_add, add_mul, smul_add]
end

variable [CharZero k] {D : Datum k ι} {n a : ℕ} (v : Vacuum D n a)
local notation "H" => Reduced D n
local notation "X" => reducedPower D n
local notation "T" => reducedTorus D n
local notation "Y" => reducedInv D n

private theorem comulE (j : ι) :
    comul (R := k) (X .pos j 1) =
      X .pos j 1 ⊗ₜ[k] T j + 1 ⊗ₜ[k] X .pos j 1 := by
  have h := ((isSkewPrimitive_E D j).map
    ((reduce D n).comp (fromOrdinaryBialgHom D))).comul_eq_tmul_add_tmul
  simp only [BialgHom.comp_apply, fromOrdinaryBialgHom_apply, E, K,
    fromOrdinary_gen, map_one] at h
  exact h.trans (add_comm _ _)

private theorem comulF (j : ι) :
    comul (R := k) (X .neg j 1) =
      X .neg j 1 ⊗ₜ[k] 1 + Y j ⊗ₜ[k] X .neg j 1 := by
  have h := ((isSkewPrimitive_F D j).map
    ((reduce D n).comp (fromOrdinaryBialgHom D))).comul_eq_tmul_add_tmul
  simp only [BialgHom.comp_apply, fromOrdinaryBialgHom_apply, F, Kinv,
    fromOrdinary_gen, map_one] at h
  exact h.trans (add_comm _ _)

private theorem cross {i j : ι} (h : i ≠ j) (b c : ℕ) :
    X .pos i b * X .neg j c = X .neg j c * X .pos i b := by
  simp only [reducedPower, ← map_mul, dp_cross D h]

private theorem right_eigen (i j : ι) (u : H) :
    v.form (u * T j * X .neg i a) =
      weight (D.param j) (displacement D .neg i a j + a) * v.form (u * X .neg i a) := by
  have e := congrArg (reduce D n) (torus_dp D .neg i a j)
  rw [map_mul, map_smul, map_mul] at e
  change T j * X .neg i a = weight (D.param j) _ • (X .neg i a * T j) at e
  rw [mul_assoc, e, mul_smul_comm, ← mul_assoc, map_smul, v.right, weight_add,
    smul_eq_mul, mul_assoc]

theorem removePos_neg (i j : ι) (u : H) :
    v.removePos i (X .neg j 1 * u) = X .neg j 1 * v.removePos i u := by
  apply move_neg (Φ := v.rightAux i) (f := fun y => v.form (y * X .neg i a))
    (fun x y => by simp [rightAux]) (comulF j)
  intro y
  rw [mul_assoc]
  exact v.lower _ _ 0

theorem removePos_pos {i j : ι} (h : j ≠ i) (u : H) :
    v.removePos i (u * X .pos j 1) =
      weight (D.param j) (displacement D .neg i a j + a) • (v.removePos i u * X .pos j 1) := by
  refine move_right (Φ := v.rightAux i) (f := fun y => v.form (y * X .neg i a))
    (fun x y => by simp [rightAux]) (comulE j) ?_ (v.right_eigen i j) u
  intro y
  rw [mul_assoc, cross h, ← mul_assoc]
  exact v.raise _ _ 0

theorem removeNeg_neg {i j : ι} (h : i ≠ j) (u : H) :
    v.removeNeg i (X .neg j 1 * u) =
      weight (D.param j) (displacement D .pos i a j + (-a : ℤ)) •
        (X .neg j 1 * v.removeNeg i u) := by
  refine move_left (Φ := v.leftAux i) (f := fun y => v.form (X .pos i a * y))
    (fun x y => by simp [leftAux]) (comulF j) ?_ ?_ u
  · intro y
    rw [← mul_assoc, cross h, mul_assoc]
    exact v.lower _ _ 0
  · intro y
    have e := slide_pos (D := D) (n := n) (a := a) i j 1
    rw [pow_one, Nat.cast_one, one_mul] at e
    rw [← mul_assoc, e, smul_mul_assoc, mul_assoc, map_smul, v.inv_left,
      weight_add, smul_eq_mul, mul_assoc]

theorem removePos_torus (i j : ι) (u : H) :
    v.removePos i (u * T j) =
      weight (D.param j) (displacement D .neg i a j + a) • (v.removePos i u * T j) := by
  refine move_torus (Φ := v.rightAux i) ?_ ((torus_groupLike D j).map (reduce D n)) u
  intro x y
  change v.rightAux i ((x * T j) ⊗ₜ[k] (y * T j)) = _ • (v.rightAux i (x ⊗ₜ[k] y) * T j)
  simp [rightAux, right_eigen, smul_smul]

theorem removeNeg_torus (i j : ι) (u : H) :
    v.removeNeg i (u * T j) = weight (D.param j) a • (v.removeNeg i u * T j) := by
  refine move_torus (Φ := v.leftAux i) ?_ ((torus_groupLike D j).map (reduce D n)) u
  intro x y
  change v.leftAux i ((x * T j) ⊗ₜ[k] (y * T j)) = _ • (v.leftAux i (x ⊗ₜ[k] y) * T j)
  simp [leftAux, ← mul_assoc, right, smul_smul]

end CatLib.QuantumGroup.Lusztig.Vacuum
