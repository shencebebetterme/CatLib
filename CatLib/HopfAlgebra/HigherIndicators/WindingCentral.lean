/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:14:34 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.IntegralSlide

/-! # Centrality of the coprime winding powers of the integral -/

@[expose] public section

noncomputable section
open scoped TensorProduct Fin.NatCast
set_option backward.isDefEq.respectTransparency false
open WithConv Coalgebra PiTensorProduct

namespace CatLib.Sweedler

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  {n m : ℕ}

theorem interleave {M : Type*} [Monoid M] (v : Fin (n+1) → M) (u : Fin n → M) (a b : M) :
    ordered (fun i => (Fin.cons a u : Fin (n+1) → M) i * v i) * b =
      a * ordered (fun i => v i * (Fin.snoc u b : Fin (n+1) → M) i) := by
  induction n generalizing a with
  | zero =>
    have e : (Fin.snoc u b : Fin 1 → M) 0 = b := Fin.snoc_last (α := fun _ : Fin 1 => M) b u
    simp [ordered, List.ofFn_succ, e, mul_assoc]
  | succ n ih =>
    obtain ⟨⟨x,w⟩, rfl⟩ := (Fin.consEquiv (n := n) (fun _ => M)).surjective u
    change ordered (fun i => (Fin.cons a (Fin.cons x w) : Fin (n+1+1) → M) i * v i) * b =
      a * ordered (fun i => v i * (Fin.snoc (Fin.cons x w) b : Fin (n+1+1) → M) i)
    rw [ordered_succ, ordered_succ (fun i => v i * _), ← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
    rw [ih (fun i => v i.succ) w x]

theorem interleave_one {M : Type*} [Monoid M] (u v : Fin (n+1) → M) (hu : u 0 = 1) :
    ordered (fun i => u i * v i) =
      ordered (fun i => v i * u (finRotate _ i)) := by
  have e := interleave v (Fin.tail u) (u 0) (u 0)
  rw [Fin.snoc_eq_cons_rotate, Fin.cons_self_tail, hu, one_mul, mul_one] at e
  exact e

theorem head_prod {M : Type*} [Monoid M] (v : Fin (n+1) → M) (x : M) :
    ordered (fun i => (if i = 0 then x else 1) * v i) = x * ordered v := by
  rw [ordered_succ, ordered_succ v]
  simp [mul_assoc]

theorem last_prod {M : Type*} [Monoid M] (v : Fin (n+1) → M) (x : M) :
    ordered (fun i => v i * (if finRotate _ i = 0 then x else 1)) = ordered v * x := by
  have e (i : Fin (n+1)) : finRotate _ i = 0 ↔ i = Fin.last n := by
    conv_lhs => rhs; rw [← finRotate_last (n := n)]
    exact (finRotate _).injective.eq_iff
  simp only [e, ordered, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_cons, List.prod_nil, Fin.castSucc_ne_last, ite_false, ite_true,
    mul_one, mul_assoc]

theorem ordered_tail (v : Fin n → H) :
    ordered (fun i => tailSlot k H i (v i)) = tprod k (Fin.cons 1 v) := by
  rw [← ordered_slots, ordered_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_one, one_mul]
  rfl


variable (σ : Equiv.Perm (Fin (n+1))) (e : Equiv.Perm (Fin (n+1)))
local notation "F" => multiply k H σ
local notation "R" => shift k H e

theorem tprod_mul (u v : Fin n → H) :
    tprod k u * tprod k v = tprod k (u * v) := (map_mul (tprodMonoidHom k) u v).symm

theorem slide_inner (h0 : σ 0 = 0) (he : ∀ i, e (σ i) = σ (finRotate _ i))
    (t : Tensor k H (n+1)) (x : H) :
    (F) ((tailDelta k n).ofConv x * t) = (F) (t * (R) ((tailDelta k n).ofConv x)) := by
  refine transfer (fun i => (tailSlot k H i).toLinearMap)
    (fun i => (tailSlot k H i).toLinearMap) ((F).comp (LinearMap.mulRight k t))
    ((F).comp ((LinearMap.mulLeft k t).comp (R).toLinearMap)) ?_ x
  intro w
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, ordered_tail, shift_tprod]
  let v : Fin (n+1) → H := Fin.cons 1 w
  suffices (F).comp (LinearMap.mulLeft k (tprod k v)) =
      (F).comp (LinearMap.mulRight k (tprod k (v ∘ e))) from DFunLike.congr_fun this t
  apply PiTensorProduct.ext
  ext u
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [tprod_mul, tprod_mul]
  simp only [multiply_apply, Pi.mul_apply, Function.comp_apply, he]
  exact interleave_one (v ∘ σ) (u ∘ σ) (by simp [v, h0])


theorem slide_outer (h0 : σ 0 = 0) (he : ∀ i, e (σ i) = σ (finRotate _ i))
    (t : Tensor k H (n+1)) (x : H) :
    (F) (slot k H 0 x * t) = x * (F) t ∧
      (F) (t * (R) (slot k H 0 x)) = (F) t * x := by
  have eq (i : Fin (n+1)) : σ i = 0 ↔ i = 0 := by
    conv_lhs => rhs; rw [← h0]
    exact σ.injective.eq_iff
  constructor
  · suffices (F).comp (LinearMap.mulLeft k (slot k H 0 x)) =
        (LinearMap.mulLeft k x).comp (F) from DFunLike.congr_fun this t
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, slot, singleAlgHom_apply, tprod_mul, multiply_apply,
      Pi.mul_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq]
    exact head_prod (v ∘ σ) x
  · suffices (F).comp (LinearMap.mulRight k ((R) (slot k H 0 x))) =
        (LinearMap.mulRight k x).comp (F) from DFunLike.congr_fun this t
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, slot, singleAlgHom_apply, shift_tprod, tprod_mul,
      multiply_apply, Pi.mul_apply, Function.comp_apply, he,
      MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq]
    exact last_prod (v ∘ σ) x

end CatLib.Sweedler

namespace CatLib.HigherIndicator
open Sweedler HopfAlgebra Words
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [CharZero k] [IsSemisimpleRing H]
local notation "I₀" => integral k H

/-- KSZ Proposition 2.1. No algebraic closure is required. -/
theorem winding_central {m r : ℕ} [NeZero m] (h : Nat.Coprime r m) (x : H) :
    Commute (Sweedler.power k (winding h) (I₀)) x := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let P := delta k (n+1) (I₀)
    let e := Equiv.addRight (r : Fin (n+1))
    have he (i) : e (winding h i) = winding h (finRotate _ i) := (winding_succ h i).symm
    have h0 : winding h 0 = 0 := zero_mul (r : Fin (n+1))
    have ih : shift k H e P = P := (integral_cocomm k H).translate r
    obtain ⟨a,b⟩ := slide_outer (winding h) e h0 he P x
    have c := slide_inner (winding h) e h0 he P (antipode k x)
    have sq : antipode k (antipode k x) = x := DFunLike.congr_fun (IntegralPairing.antipode_sq_eq_one k H) x
    rw [← slide_left, sq] at c
    have d : P * shift k H e ((tailDelta k n).ofConv (antipode k x)) =
        P * shift k H e (slot k H 0 x) := by
      conv_lhs => lhs; rw [← ih]
      rw [← map_mul, ← slide_right, sq, map_mul, ih]
    rw [d] at c
    exact (a.symm.trans (c.trans b)).symm

theorem ordinary_central (m : ℕ) (x : H) :
    Commute (HopfIndicator.power k H m (I₀)) x := by
  cases m with
  | zero =>
    change Commute ((toConv (LinearMap.id : H →ₗ[k] H) ^ 0).ofConv (I₀)) x
    rw [pow_zero, LinearMap.convOne_apply]
    exact Algebra.commutes _ _
  | succ n =>
    have w : winding (Nat.coprime_one_left (n+1)) = Equiv.refl _ := by
      ext i
      change (i * (↑(1 : ℕ) : Fin (n+1))).val = _
      simp
    rw [← ordinary, ← w]
    exact winding_central k H _ _

end CatLib.HigherIndicator
