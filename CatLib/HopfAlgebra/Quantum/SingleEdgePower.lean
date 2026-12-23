/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:44:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SimplePowerHopf
public import CatLib.HopfAlgebra.Quantum.SingleEdgeAdjoint

/-! # The nonsimple root power on a single Dynkin edge -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra Bialgebra HopfAlgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SingleEdge
variable {k ι : Type*} [Field k] (D : Datum k ι) (i j : ι)
    (a : D.A i j = -1) (b : D.A j i = -1)
local notation "X" => E D i
local notation "Y" => E D j
local notation "P" => K D i
local notation "T" => K D j
local notation "W" => weight (D.param i)
local notation "R" => bracket (W 1) (E D i) (E D j)
local notation "M" => (W (-1) - W 1) • (E D i ⊗ₜ[k] (E D j * K D i))

include a b

theorem parameter : D.param j = D.param i := by
  have e := D.symm i j
  rw [a,b] at e
  rw [Datum.param,Datum.param,show D.d j = D.d i by omega]

theorem coproduct_root :
    comul («R» := k) (R) = 1 ⊗ₜ[k] (R) + M + (R) ⊗ₜ[k] (P*T) := by
  have tor : T * P = P * T := (relations D).torus j i
  have py : P * Y = W (-1) • (Y * P) := by rw [K_mul_E,Datum.w,a]
  have tx : T * X = W (-1) • (X * T) := by rw [K_mul_E,Datum.w,b,parameter D i j a b]
  simp only [bracket,map_sub,map_smul,comul_mul,(isSkewPrimitive_E D i).comul_eq_tmul_add_tmul,
    (isSkewPrimitive_E D j).comul_eq_tmul_add_tmul,add_mul,mul_add,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,tor,py,tx,tmul_smul,smul_tmul',
    smul_add,smul_smul,← weight_add,add_neg_cancel,weight_zero,one_smul,tmul_sub,sub_tmul,
    sub_smul]
  abel

omit a b in
theorem toral_root (m : ι) (hm : D.A m i + D.A m j = 1) (hp : D.param m = D.param i) :
    K D m * R = W 1 • (R * K D m) := by
  simp only [bracket,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc,← mul_assoc,K_mul_E]
  rw [mul_assoc (E D i),mul_assoc (E D j) (K D m)]
  simp only [K_mul_E,Datum.w,hp,mul_smul_comm,smul_smul,← weight_add,hm,
    show D.A m j + D.A m i = 1 by omega,smul_sub,mul_assoc]

omit b in
theorem torus_one : P * R = W 1 • (R * P) :=
  toral_root D i j i (by rw [D.diag,a]; decide) rfl

theorem torus_two : T * R = W 1 • (R * T) :=
  toral_root D i j j (by rw [D.diag,b]; decide) (parameter D i j a b)

theorem twist_left : R * X = W 1 • (X * R) := by
  have ne : i ≠ j := by rintro rfl; rw [D.diag] at a; contradiction
  have h : serre (D.param i) 1 (X) (Y) = 0 := by
    simpa only [Datum.mult,a,show (-(-1:ℤ)).toNat = 1 by rfl] using (relations D).serreE i j ne
  rw [left _ _ _ h,smul_smul,← weight_add,add_neg_cancel,weight_zero,one_smul]

theorem twist_right : Y * R = W 1 • (R * Y) := by
  have ne : j ≠ i := by rintro rfl; rw [D.diag] at b; contradiction
  have h : serre (D.param i) 1 (Y) (X) = 0 := by
    simpa only [Datum.mult,b,show (-(-1:ℤ)).toNat = 1 by rfl,parameter D i j a b] using
      (relations D).serreE j i ne
  rw [right _ _ _ h,smul_smul,← weight_add,add_neg_cancel,weight_zero,one_smul]

theorem plane_outer :
    ((R) ⊗ₜ[k] (P*T)) * (1 ⊗ₜ[k] (R)) =
      W 2 • ((1 ⊗ₜ[k] (R)) * ((R) ⊗ₜ[k] (P*T))) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,mul_one,mul_assoc,torus_two D i j a b,mul_smul_comm,← mul_assoc,
    torus_one D i j a,smul_mul_assoc,mul_assoc,smul_smul,← weight_add,tmul_smul]
  rfl

theorem plane_first :
    (M) * (1 ⊗ₜ[k] (R)) = W 2 • ((1 ⊗ₜ[k] (R)) * (M)) := by
  rw [smul_mul_assoc,mul_smul_comm,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,mul_assoc,torus_one D i j a,
    mul_smul_comm,← mul_assoc,twist_right D i j a b,smul_mul_assoc,mul_assoc,
    smul_smul,← weight_add,tmul_smul,smul_comm]
  rfl

theorem plane_last :
    ((R) ⊗ₜ[k] (P*T)) * (M) = W 2 • ((M) * ((R) ⊗ₜ[k] (P*T))) := by
  have u : P * T * (Y * P) = W 1 • (Y * P * (P * T)) := by
    have tor : T * P = P * T := (relations D).torus j i
    rw [← mul_assoc,mul_assoc (P) (T) (Y),K_mul_E,mul_smul_comm,← mul_assoc,
      K_mul_E,smul_mul_assoc (D.w i j),smul_mul_assoc (D.w j j),smul_mul_assoc (D.w i j),
      smul_smul,Datum.w,Datum.w,a,D.diag,parameter D i j a b,← weight_add,
      mul_assoc (Y*P),tor]
    rfl
  rw [mul_smul_comm,smul_mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,u,twist_left D i j a b,tmul_smul,smul_tmul',
    smul_smul (W 1),← weight_add,smul_comm]
  rfl

variable {l : ℕ} [NeZero l] (hw : IsPrimitiveRoot (D.w i i) l)
include hw

theorem coproduct_power :
    comul («R» := k) ((R)^l) =
      1 ⊗ₜ[k] ((R)^l) + (W (-1) - W 1)^l • ((X^l) ⊗ₜ[k] ((Y*P)^l)) +
        ((R)^l) ⊗ₜ[k] ((P*T)^l) := by
  rw [Datum.w,D.diag] at hw
  rw [comul_pow,coproduct_root D i j a b,QuantumPlane.add_pow_root
    (a := 1 ⊗ₜ[k] (R) + M) (b := (R) ⊗ₜ[k] (P*T)) hw,
    QuantumPlane.add_pow_root (a := 1 ⊗ₜ[k] (R)) (b := M) hw (plane_first D i j a b)]
  · simp [Algebra.TensorProduct.tmul_pow,smul_pow]
  rw [mul_add,add_mul,plane_last D i j a b,plane_outer D i j a b,smul_add]

theorem primitive_power {H : Type*} [Ring H] [Bialgebra k H] (π : U D →ₐc[k] H)
    (zero : π (X)^l = 0) (pi : π (P)^l = 1) (pj : π (T)^l = 1) :
    IsPrimitiveElem k (π (R)^l) := by
  have comm : Commute (P) (T) := (relations D).torus i j
  rw [isPrimitiveElem_iff_comul_eq_tmul_add_tmul,← map_pow,
    ← CoalgHomClass.map_comp_comul_apply,coproduct_power D i j a b hw,comm.mul_pow]
  simp [map_pow,zero,pi,pj]

theorem finite_power {H : Type*} [Ring H] [Bialgebra k H] [CharZero k]
    [FiniteDimensional k H] (π : U D →ₐc[k] H) (pi : π (P)^l = 1) (pj : π (T)^l = 1) :
    π (R)^l = 0 := by
  have e := (skew_E_pow D i hw).map π
  rw [map_one,map_pow,pi,map_pow] at e
  exact finiteBialgebra_primitive_eq_zero (primitive_power D i j a b hw π
    (finiteBialgebra_primitive_eq_zero e) pi pj)

end SingleEdge
end CatLib.QuantumGroup
