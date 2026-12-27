/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:08:43 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.PermutationMonoid
public import CatLib.HopfAlgebra.HigherIndicators.Arithmetic

/-! # The cyclic trace formula for a general coprime winding -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open Sweedler WithConv Module
open scoped Fin.NatCast
set_option backward.isDefEq.respectTransparency false

namespace Words
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

theorem matrix_paths {m : ℕ} (a : Fin (m+1) → Matrix ι ι R) (i j : ι) :
    ∑ v : Fin m → ι, ordered (fun l => a l (front i v l) (back v j l)) = ordered a i j := by
  induction m generalizing i with
  | zero =>
    have e (v : Fin 0 → ι) : back v j = front j v := by
      funext t
      have : t = 0 := Fin.ext (by simp)
      subst t
      rfl
    simp [e, ordered, List.ofFn_succ, front]
  | succ m ih =>
    rw [sum_front, ordered_succ a, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← ih (fun l => a l.succ) r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [back_front, ordered_succ]
    simp only [front, Fin.cons_zero, Fin.cons_succ]

theorem matrix_cycle {m : ℕ} [NeZero m] (a : Fin m → Matrix ι ι R) :
    ∑ v : Fin m → ι, ordered (fun l => a l (v l) (left v l)) = (ordered a).trace := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [sum_front]
    simp only [left_front, matrix_paths]
    rfl

variable {m : ℕ} [NeZero m]

def winding {r : ℕ} (h : Nat.Coprime r m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun i => i * (r : Fin m)) (by
    apply Finite.injective_iff_bijective.mp
    intro i j e
    apply Fin.ext
    have u : Nat.ModEq m (i.val * r) (j.val * r) := by
      simpa [Nat.ModEq, Fin.val_mul, Fin.val_natCast, Nat.mul_mod] using congrArg Fin.val e
    exact Nat.ModEq.eq_of_lt_of_lt (u.cancel_right_of_coprime h.symm) i.isLt j.isLt)

theorem winding_succ {r : ℕ} (h : Nat.Coprime r m) (i : Fin m) :
    winding h (finRotate m i) = winding h i + (r : Fin m) := by
  change finRotate m i * (r : Fin m) = i * (r : Fin m) + _
  rw [finRotate_apply, add_mul, one_mul]


/-- The linear algebra identity of §2.3, with a separate matrix for each leg. -/
theorem matrix_winding {k : Type*} [CommSemiring k] {r : ℕ} (h : Nat.Coprime r m)
    (a : Fin m → Matrix ι ι k) :
    ∑ v : Fin m → ι, ∏ l, a l (v l) (left^[r] v l) =
      (ordered (fun i => a (winding h i))).trace := by
  rw [← matrix_cycle]
  apply Fintype.sum_equiv ((winding h).symm.arrowCongr (Equiv.refl ι))
  intro v
  rw [ordered, Fin.prod_ofFn]
  symm
  apply Fintype.prod_equiv (winding h)
  intro i
  simp only [left_iterate, left, Function.comp_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Equiv.symm_symm, winding_succ]

omit [NeZero m] in
theorem product_rotate_pow {k : Type*} [Field k] (a : Matrix (Fin m → ι) (Fin m → ι) k)
    (v w : Fin m → ι) (r : ℕ) :
    (a * rotate k ι m ^ r) v w = a v (left^[r] w) := by
  induction r generalizing w with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, product_rotate, ih, Function.iterate_succ_apply]

end Words


open Words PiTensorProduct
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
  {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
  {m r : ℕ}
local notation "C" => coeff k π b
local notation "M" => LinearMap.toMatrixAlgEquiv b
local notation "A" => tensorRep k π b
local notation "R" => rotate k ι
local notation "Q" => projection k π b
local notation "W" m => (Fin m → ι) → k
local notation "E" => Matrix.toLinAlgEquiv'
local notation "U" => invariants k π b
set_option maxHeartbeats 600000

theorem ordinary (m : ℕ) (x : H) :
    Sweedler.power k (Equiv.refl (Fin m)) x = HopfIndicator.power k H m x := power_id x

def leg (v w : Fin m → ι) : Tensor k H m →ₗ[k] k :=
  lift ((MultilinearMap.mkPiAlgebraFin k m k).compLinearMap
    (fun i => ((C) (v i) (w i)).ofConv))

theorem leg_apply (v w : Fin m → ι) (y : Fin m → H) :
    leg k π b v w (tprod k y) = ∏ i, (M) (π (y i)) (v i) (w i) := by
  simp only [leg, lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, Fin.prod_ofFn, coeff_apply]

variable [FiniteDimensional k H]

theorem leg_delta (v w : Fin m → ι) (x : H) :
    leg k π b v w (delta k m x) = (A) m x v w := by
  rw [tensorRep_apply]
  exact evaluate (fun i => ((C) (v i) (w i)).ofConv) (leg k π b v w)
    LinearMap.id (fun y => by
      simp only [leg_apply, ordered, coeff_apply, Fin.prod_ofFn, LinearMap.id_apply]) x

variable [NeZero m]

omit [FiniteDimensional k H] in
theorem character_legs (h : Nat.Coprime r m) :
    ∑ v : Fin m → ι, leg k π b v (left^[r] v) =
    (character k π).ofConv.comp (multiply k H (winding h)) := by
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, leg_apply,
    LinearMap.comp_apply, multiply_apply]
  rw [matrix_winding h (fun i => (M) (π (y i)))]
  change _ = LinearMap.trace k V (π (ordered fun i => y (winding h i)))
  rw [LinearMap.trace_eq_matrix_trace k b, ordered_map π, ← ordered_map (M)]
  rfl


/-- KSZ §2.3 holds on every input, before averaging over the integral. -/
theorem trace_winding (h : Nat.Coprime r m) (x : H) :
    ((A) m x * (R) m ^ r).trace =
      (character k π).ofConv (Sweedler.power k (winding h) x) := by
  have e := DFunLike.congr_fun (character_legs k π b h) (delta k m x)
  simpa only [LinearMap.sum_apply, leg_delta, LinearMap.comp_apply, Matrix.trace,
    Matrix.diag_apply, product_rotate_pow, Sweedler.power] using e

variable [CharZero k] [IsSemisimpleRing H]

theorem first_winding (h : Nat.Coprime r m) :
    LinearMap.trace k ((U) m) (rotation k π b m ^ r) =
      (character k π).ofConv (Sweedler.power k (winding h) (integral k H)) := by
  let f : (W m) →ₗ[k] ((U) m) := ((E) ((Q) m)).rangeRestrict ∘ₗ (E) ((R) m) ^ r
  have e : rotation k π b m ^ r = f ∘ₗ ((U) m).subtype := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx := ((rotation k π b m ^ r) x).property
    rw [rotation, Module.End.pow_restrict] at hx ⊢
    exact ((averaging k π b m).map_id _ hx).symm
  rw [e, LinearMap.trace_comp_comm']
  change LinearMap.trace k (W m) ((E) ((Q) m) * (E) ((R) m) ^ r) = _
  rw [← map_pow, ← map_mul]
  exact (Matrix.trace_toLin'_eq _).trans (trace_winding k π b h _)

variable [IsAlgClosed k] [FiniteDimensional k V]

theorem galois_winding {ζ : k} (h : IsPrimitiveRoot ζ m) (σ : k ≃ₐ[ℚ] k)
    (hr : Nat.Coprime r m) (e : σ ζ = ζ ^ r) :
    σ (indicator k π m) =
      (character k π).ofConv (Sweedler.power k (winding hr) (integral k H)) := by
  let b := Module.finBasis k V
  have a := galois_rotation k π b h σ r 1 e
  rwa [pow_one, first, one_mul, first_winding k π b hr] at a

end CatLib.HigherIndicator
