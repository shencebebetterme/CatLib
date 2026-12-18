/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:01:09 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Coefficients

/-! # Cyclic rotation commutes with projection to invariant words -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

namespace Words
variable (k ι : Type*) [Field k] [Fintype ι] [DecidableEq ι] (m : ℕ)

def rotate : Matrix (Fin m → ι) (Fin m → ι) k :=
  Matrix.of fun v w => if v = left w then 1 else 0

variable {k ι m} (a : Matrix (Fin m → ι) (Fin m → ι) k) (v w : Fin m → ι)

theorem product_rotate : (a * rotate k ι m) v w = a v (left w) := by
  simp [Matrix.mul_apply,rotate]

theorem rotate_product : (rotate k ι m * a) (left v) w = a v w := by
  have inj : Function.Injective (left (m := m) (ι := ι)) := by
    intro x y h
    funext i
    obtain ⟨j,rfl⟩ := (finRotate m).surjective i
    exact congrFun h j
  simp [Matrix.mul_apply,rotate,inj.eq_iff]

theorem rotate_period [NeZero m] : rotate k ι m ^ m = 1 := by
  have e (j : ℕ) (w : Fin m → ι) (v : Fin m → ι) :
      (rotate k ι m ^ j) v w = (1 : Matrix _ _ k) v (left^[j] w) := by
    induction j generalizing w with
    | zero => rfl
    | succ j ih => rw [pow_succ,product_rotate,ih,Function.iterate_succ_apply]
  ext v w
  rw [e,left_period]

end Words
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open Words
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
local notation "C" => coeff k π b
local notation "M" => LinearMap.toMatrixAlgEquiv b
attribute [local instance] dualHopfAlgebra

variable [CharZero k] [IsSemisimpleRing H]
local notation "A" => tensorRep k π b

def projection (m : ℕ) := (A) m (I₀)
local notation "R" => rotate k ι
local notation "Q" => projection k π b

omit [CharZero k] in
theorem projection_sq (m : ℕ) : (Q) m * (Q) m = (Q) m := by
  rw [projection,← map_mul,integral_mul_self]

theorem rotate_entry (m : ℕ) (v w : Fin m → ι) :
    (Q) m (left v) (left w) = (Q) m v w := by
  rw [projection,tensorRep_apply,tensorRep_apply]
  cases m with
  | zero => simp
  | succ m =>
    obtain ⟨⟨i,v⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => ι)).surjective v
    obtain ⟨⟨j,w⟩,rfl⟩ := (Fin.consEquiv (n := m) (fun _ => ι)).surjective w
    change (entry (C) (left (front i v)) (left (front j w))).ofConv (I₀) =
      (entry (C) (front i v) (front j w)).ofConv (I₀)
    rw [left_front,left_front,entry_back,entry_front,cyclic]

theorem rotation_commutes (m : ℕ) : Commute ((Q) m) ((R) m) := by
  apply Matrix.ext
  intro v w
  have e : left (v ∘ (finRotate m).symm) = v := by
    funext i
    exact congrArg v ((finRotate m).symm_apply_apply i)
  rw [← e,product_rotate,rotate_product,rotate_entry]

omit [CharZero k] [IsSemisimpleRing H] [FiniteDimensional k H] in
theorem character_eq : character k π = ∑ i, (C) i i := by
  apply WithConv.ext
  ext x
  change LinearMap.trace k V (π x) = _
  rw [LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace, Matrix.diag_apply, WithConv.ofConv_sum, LinearMap.sum_apply, coeff_apply]
  rfl

omit [CharZero k] in
theorem trace_projection (m : ℕ) :
    ((Q) m).trace = (character k π ^ m).ofConv (I₀) := by
  rw [character_eq k π b,← sum_diagonal]
  simp only [Matrix.trace,Matrix.diag_apply,projection,tensorRep_apply,WithConv.ofConv_sum,
    LinearMap.sum_apply]

omit [CharZero k] in
/-- The first formula on the whole word space, with the averaging projector. -/
theorem first_projected (m : ℕ) :
    ((Q) (m+1) * (R) (m+1)).trace = indicator k π (m+1) := by
  have e : (∑ v : Fin (m+1) → ι, entry (C) v (left v)).ofConv (I₀) =
      indicator k π (m+1) := by
    rw [sum_cyclic]
    change _ = LinearMap.trace k V (π ((P) (m+1) (I₀)))
    rw [LinearMap.trace_eq_matrix_trace k b]
    simp only [WithConv.ofConv_sum, LinearMap.sum_apply,coeff_power, Matrix.trace,Matrix.diag_apply]
    rfl
  simpa only [Matrix.trace,Matrix.diag_apply,product_rotate,projection,tensorRep_apply,
    WithConv.ofConv_sum,LinearMap.sum_apply] using e

end CatLib.HigherIndicator
