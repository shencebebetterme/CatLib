/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:28:11 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenEquality

/-! # Donoho–Stark for tracial Fourier transforms

A Hilbert–Schmidt isometry between finite tracial algebras with an
endpoint norm bound has the same bound for the inverse. The support
estimate follows by a cycle of four inequalities, all sharp when
the support product is minimal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

structure TraceFourier (t : A →ₗ[ℂ] ℂ) (u : B →ₗ[ℂ] ℂ) where
  source : IsPositiveTrace t
  target : IsPositiveTrace u
  transform : A ≃ₗ[ℂ] B
  plancherel (x y : A) : u (star (transform x) * transform y) = t (star x * y)

namespace TraceFourier
variable {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} (T : TraceFourier t u)

def inverse : TraceFourier u t where
  source := T.target
  target := T.source
  transform := T.transform.symm
  plancherel x y := by
    rw [← T.plancherel,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem pair (x : A) (y : B) :
    t (star x * T.transform.symm y) = u (star (T.transform x) * y) := by
  rw [← T.plancherel,LinearEquiv.apply_symm_apply]

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
local notation "p" => T.source
local notation "q" => T.target

def Bound (C : ℝ) : Prop :=
  ∀ x, (q).schatten 0 (T.transform x) ≤ C * (p).schatten 1 x

theorem isometry (x : A) : (q).schatten (1/2) (T.transform x) = (p).schatten (1/2) x := by
  apply (sq_eq_sq₀ ((q).schatten_nonneg _ _) ((p).schatten_nonneg _ _)).mp
  rw [(q).schatten_two,T.plancherel,(p).schatten_two]

variable {T} {C : ℝ}

theorem Bound.inverse (h : T.Bound C) (hC : 0 ≤ C) : T.inverse.Bound C := by
  intro y
  apply (p).schatten_le (by simp) (mul_nonneg hC ((q).schatten_nonneg _ _))
  intro x hx
  change ‖t (star (T.transform.symm y) * x)‖ ≤ _
  rw [(p).pair_star x,norm_star,T.pair]
  rw [sub_zero] at hx
  refine ((q).holder (a := 0) (by simp) (T.transform x) y).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_right ((h x).trans (mul_le_of_le_one_right hC hx))
    ((q).schatten_nonneg _ _)

theorem Bound.support (h : T.Bound C) (hC : 0 ≤ C) (x : A) :
    (q).schatten 0 (T.transform x) ≤ C * ((p).schatten 0 x * (p).size x) :=
  (h x).trans (mul_le_mul_of_nonneg_left ((p).schatten_one_le _) hC)

theorem Bound.uncertainty (h : T.Bound C) (hC : 0 ≤ C) {x : A} (nx : x ≠ 0) :
    1 ≤ C ^ 2 * (p).size x * (q).size (T.transform x) := by
  have l := (h.inverse hC).support hC (T.transform x)
  change (p).schatten 0 (T.transform.symm (T.transform x)) ≤ _ at l
  rw [LinearEquiv.symm_apply_apply] at l
  apply le_of_mul_le_mul_right _ ((p).schatten_pos 0 nx)
  rw [one_mul]
  refine l.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.support hC x) ((q).size_nonneg _)) hC).trans_eq ?_)
  ring

theorem Bound.extremal (h : T.Bound C) (hC : 0 < C) {x : A} (nx : x ≠ 0)
    (e : C ^ 2 * (p).size x * (q).size (T.transform x) = 1) :
    (q).schatten 0 (T.transform x) = C * (p).schatten 1 x ∧
      ∃ (c : ℂ) (v : A), v * star v * v = v ∧ x = c • v := by
  have l := (h.inverse hC.le).support hC.le (T.transform x)
  change (p).schatten 0 (T.transform.symm (T.transform x)) ≤ _ at l
  rw [LinearEquiv.symm_apply_apply] at l
  have n : T.transform x ≠ 0 := fun t => nx (T.transform.injective (t.trans (map_zero _).symm))
  have rev : C * ((p).schatten 0 x * (p).size x) ≤ (q).schatten 0 (T.transform x) := by
    apply le_of_mul_le_mul_right _ ((q).size_pos n)
    apply le_of_mul_le_mul_left _ hC
    refine le_trans (le_of_eq ?_) l
    calc
      _ = C ^ 2 * (p).size x * (q).size (T.transform x) * (p).schatten 0 x := by ring
      _ = _ := by rw [e,one_mul]
  refine ⟨le_antisymm (h x) ((mul_le_mul_of_nonneg_left ((p).schatten_one_le _) hC.le).trans rev),
    ((p).support_partial_iff _).mp ?_⟩
  exact le_antisymm ((p).schatten_one_le _)
    (le_of_mul_le_mul_left (rev.trans (h x)) hC)

end TraceFourier
end CatLib
