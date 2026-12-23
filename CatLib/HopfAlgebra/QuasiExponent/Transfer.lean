/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:31:32 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Convolution
public import CatLib.HopfAlgebra.AntipodeLifting

/-! # A linear operator detecting the quasi-exponent in families

Use a polynomial in the antipode in place of its inverse. A common multiple
of the quasi-exponents suffices to compute the inverse square on every fiber.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv HopfExponent Module
open scoped RingTheory.LinearMap TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable (R H : Type*) [CommRing R] [Ring H] [HopfAlgebra R H]

def transfer (N : ℕ) : End R (End R H) where
  toFun f := (toConv LinearMap.id *
    toConv ((((antipode R)^2)^(N-1) : End R H) ∘ₗ f) : WithConv (End R H)).ofConv
  map_add' f g := by simp only [LinearMap.comp_add,toConv_add,mul_add,ofConv_add]
  map_smul' r f := by simp only [LinearMap.comp_smul,toConv_smul,mul_smul_comm,
    ofConv_smul,RingHom.id_apply]

end

universe u
variable (k H : Type u) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] {N : ℕ} (hN : 0 < N) (d : qexp k H ∣ N)
local notation "T" => transfer k H N
local notation "F" => WithConv (End k H)
include hN d

theorem transfer_apply (f : End k H) :
    (T) f = (toConv LinearMap.id * (shift k H).convPostcomp (toConv f) : F).ofConv := by
  have h := (shift_formula hN ((square_order k H).trans d)).symm
  unfold transfer
  simp only [LinearMap.coe_mk,AddHom.coe_mk,h]
  rfl

theorem transfer_pow (n : ℕ) (f : End k H) :
    ((T)^n) f = (power k H n * ((shift k H)^n).convPostcomp (toConv f)).ofConv := by
  induction n with
  | zero => rw [pow_zero,End.one_apply,power,one_mul,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',End.mul_apply,ih,transfer_apply k H hN d,toConv_ofConv,map_mul,
      power,← mul_assoc,pow_succ' (shift k H)]
    rfl

theorem transfer_difference (n m j : ℕ) :
    (((T)^n - 1)^m) (power k H j).ofConv = difference k H n m j := by
  induction m generalizing j with
  | zero => rw [pow_zero,End.one_apply,difference_zero]
  | succ m ih =>
    rw [pow_succ,End.mul_apply,LinearMap.sub_apply,End.one_apply,map_sub,
      transfer_pow k H hN d,toConv_ofConv,← power_add,ih,ih,difference_succ]

theorem transfer_test (n : ℕ) : qexp k H ∣ n ↔ IsNilpotent ((T)^n - 1) := by
  constructor
  · intro h
    obtain ⟨a,m,hm⟩ := (convolution_test k H _).mp h
    have e : (shift k H)^n = AlgHom.id k H := by
      ext x
      have t := shift_cancel k H n x
      rw [orderOf_dvd_iff_pow_eq_one.mp a,End.one_apply] at t
      exact t
    have t (j : ℕ) (f : End k H) :
        (((T)^n - 1)^j) f = ((power k H n - 1)^j * toConv f).ofConv := by
      induction j with
      | zero => rw [pow_zero,End.one_apply,pow_zero,one_mul]
      | succ j ih =>
        rw [pow_succ' ((T)^n - 1),End.mul_apply,ih,LinearMap.sub_apply,
          transfer_pow k H hN d,e,End.one_apply,pow_succ',mul_assoc,sub_mul,one_mul,ofConv_sub]
        rfl
    exact ⟨m,LinearMap.ext fun f => by rw [t,hm,zero_mul]; rfl⟩
  · rintro ⟨m,hm⟩
    exact (difference_test k H n).mpr ⟨m,by rw [← transfer_difference k H hN d,hm]; rfl⟩

omit hN d

section
open AntipodeLifting
variable (R A K : Type*) [CommRing R] [Ring A] [HopfAlgebra R A] [CommRing K] [Algebra R K]
local notation "B" => K ⊗[R] A
local notation "ι" => TensorProduct.mk R K A 1

private theorem antipode_sq_pow (m : ℕ) (x : A) :
    (((antipode K (A := B))^2)^m) ((ι) x) = (ι) ((((antipode R)^2)^m) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ' ((antipode R)^2),End.mul_apply,ih]
    let y : A := (((antipode R)^2)^m) x
    change antipode K (antipode K ((1 : K) ⊗ₜ[R] y)) =
      (1 : K) ⊗ₜ[R] antipode R (antipode R y)
    simp [TensorProduct.antipode_def]

private theorem transfer_tmul (N : ℕ) (f : End R A) (a : A) :
    transfer K (B) N ((inclusion R A K).endHom f) ((ι) a) = (ι) (transfer R A N f a) := by
  let j := inclusion R A K
  change (toConv LinearMap.id * toConv ((((antipode K)^2)^(N-1) : End K (B)) ∘ₗ
      j.endHom f) : WithConv (End K (B))) ((1 : K) ⊗ₜ[R] a) =
    (1 : K) ⊗ₜ[R] (toConv LinearMap.id * toConv ((((antipode R)^2)^(N-1) : End R A) ∘ₗ
      f) : WithConv (End R A)) a
  rw [LinearMap.convMul_apply,LinearMap.convMul_apply,TensorProduct.comul_tmul,
    Bialgebra.comul_one,Algebra.TensorProduct.one_def]
  generalize comul (R := R) a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul x y =>
    simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul,LinearMap.mul'_apply,LinearMap.id_apply,LinearMap.comp_apply]
    rw [show j.endHom f ((1 : K) ⊗ₜ[R] y) = (ι) (f y) from j.endHom_comp_apply f y,
      antipode_sq_pow,TensorProduct.mk_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul]

variable [Module.Finite R A] [Module.Free R A]

theorem transfer_baseChange (N : ℕ) :
    (inclusion R A K).end.endHom (transfer R A N) = transfer K (B) N := by
  let j := inclusion R A K
  apply LinearMap.ext
  intro g
  induction g using j.end.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | smul _ _ h => simp [h]
  | tmul f =>
    rw [IsBaseChange.endHom_comp_apply]
    apply LinearMap.ext
    intro x
    induction x using j.inductionOn with
    | add x y hx hy => simp [hx,hy]
    | smul _ _ h => simp [h]
    | tmul a =>
      rw [IsBaseChange.endHom_comp_apply]
      exact (transfer_tmul R A K N f a).symm

end

end CatLib.QuasiExponent
