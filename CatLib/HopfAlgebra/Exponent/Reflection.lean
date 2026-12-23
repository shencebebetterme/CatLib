/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:53:20 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.PeriodDeterminant
public import CatLib.HopfAlgebra.Exponent.Specialization

/-! # Prime-to-characteristic convolution periods survive specialization -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open WithConv Module Finset QuasiExponent AntipodeLifting
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {R k V W : Type*} [CommRing R] [Field k] [Algebra R k]
  [IsLocalHom (algebraMap R k)] [AddCommGroup V] [Module R V] [Free R V] [Module.Finite R V]
  [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower R k W]
  {f : V →ₗ[R] W} (j : IsBaseChange k f)

theorem reflect_torsion {T : End R V} {N : ℕ} (hT : T^N = 1) (nz : (N:k) ≠ 0)
    (hf : j.endHom T = 1) : T = 1 := by
  let S := ∑ i ∈ range N, T^i
  have red : j.endHom S = algebraMap k (End k W) N := by
    unfold S
    rw [map_sum]
    simp only [endHom_pow,hf,one_pow,sum_const,card_range,Algebra.algebraMap_eq_smul_one,
      Nat.cast_smul_eq_nsmul]
  have u : IsUnit S := by
    rw [LinearMap.isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit (algebraMap R k)
    rw [← IsBaseChange.det_endHom k _ j,red]
    exact ((isUnit_iff_ne_zero.mpr nz).map (algebraMap k (End k W))).map LinearMap.det
  have eq : S * (T - 1) = 0 := (geom_sum_mul T N).trans (sub_eq_zero.mpr hT)
  exact sub_eq_zero.mp (u.mul_right_inj.mp (eq.trans (mul_zero S).symm))

end

variable (R A : Type*) [CommRing R] [Ring A] [HopfAlgebra R A]
local notation "I" => (toConv LinearMap.id : WithConv (End R A))

theorem ordinary_transfer (n : ℕ) (a : WithConv (End R A)) :
    (transfer R A 1 ^ n) a.ofConv = ((I)^n * a).ofConv := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',End.mul_apply,ih,pow_succ' (I),mul_assoc]
    rfl

theorem transfer_period (n : ℕ) : (transfer R A 1)^n = 1 ↔ Period R A n := by
  have e : Period R A n ↔ (I)^n = 1 := by
    unfold Period ordinary
    rw [pow_zero,ofConv_injective.eq_iff]
  rw [e]
  constructor
  · intro h
    have t := ordinary_transfer R A n 1
    rw [h,End.one_apply,mul_one] at t
    exact ofConv_injective t.symm
  intro h
  apply LinearMap.ext
  intro x
  rw [← ofConv_toConv x,ordinary_transfer,h,one_mul]
  rfl

variable [Module.Finite R A] [Free R A] (k : Type*) [Field k] [Algebra R k]
    [IsLocalHom (algebraMap R k)]

theorem period_reflect {N n : ℕ} (given : Period R A N) (nz : (N:k) ≠ 0)
    (special : Period k (k ⊗[R] A) n) : Period R A n := by
  rw [← transfer_period] at given special ⊢
  apply reflect_torsion (inclusion R A k).end _ nz
  · rw [endHom_pow,transfer_baseChange,special]
  rw [pow_right_comm,given,one_pow]

end CatLib.HopfExponent
