/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:12:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.TensorSquare

/-! # The signed bialgebra identity

When the second leg of the first input has degree one, moving it
past the first leg of the second input introduces parity. The two
extra translations on the second coproduct cancel by coassociativity.
-/

@[expose] public section
noncomputable section
namespace CatLib.ParityCharacter
open Coalgebra HopfAlgebra Super TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (z : ParityCharacter k H)
local notation "Δ" => comul (R := k) (A := H)
local notation "L" => z.left.toLinearMap
local notation "R" => z.right.toLinearMap
local notation "T" => z.parity.toLinearMap
local notation "B" => H ⊗[k] H
local notation "P" => TensorProduct.map (T) (T)

theorem middle_power (i j : Bool) (x : H) :
    TensorProduct.map (power (L) i) (power (L) j) (power ((T).rTensor H) j ((Δ) x)) =
      power ((L).rTensor H) (i ^^ j) ((Δ) x) := by
  cases j
  · cases i
    · simp [power]
    · rfl
  · have e (v : B) :
        TensorProduct.map (power (L) i) (L) ((T).rTensor H v) =
          power ((L).rTensor H) (i ^^ true) (TensorProduct.map (R) (L) v) := by
      induction v using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add,ha,hb]
      | tmul a b =>
        cases i <;> simp [power,parity_apply]
    exact (e ((Δ) x)).trans (congrArg (power ((L).rTensor H) (i ^^ true)) (z.middle x))

variable [NeZero (2 : k)]

theorem tensorMul_translate (v : B) (y : H) :
    tensorMul (T) z.superMul v ((Δ) y) =
      twist (P) ((L).rTensor H) (LinearMap.mul k (B)) v ((Δ) y) := by
  induction v using tensor_induction (p := T) z.parity_parity with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | homogeneous i j a b ha hb =>
    rw [tensorMul,twist_apply (hb.second a),twist_apply (ha.tmul hb),
      TensorProduct.map₂_apply_tmul]
    have e (w : B) : TensorProduct.map (z.superMul a) (z.superMul b) w =
        (a ⊗ₜ[k] b) * TensorProduct.map (power (L) i) (power (L) j) w := by
      induction w using TensorProduct.inductionOn with
      | add c d hc hd => rw [map_add,map_add,hc,hd,mul_add]
      | tmul c d =>
        rw [TensorProduct.map_tmul,TensorProduct.map_tmul,z.superMul_of_degree ha,
          z.superMul_of_degree hb,Algebra.TensorProduct.tmul_mul_tmul]
    rw [e,middle_power]
    rfl

theorem comul_superMul (x y : H) :
    (Δ) (z.superMul x y) = tensorMul (T) z.superMul ((Δ) x) ((Δ) y) := by
  rw [tensorMul_translate]
  induction x using degree_induction (p := T) z.parity_parity with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | homogeneous i a ha =>
    have h : HasDegree (P) i ((Δ) a) := by
      rw [HasDegree,← comul_parity,show z.parity a = _ from ha,sign_map]
    rw [twist_apply h,z.superMul_of_degree ha,Bialgebra.comul_mul]
    have e : (Δ) (power (L) i y) = power ((L).rTensor H) i ((Δ) y) := by
      cases i
      · rfl
      · exact z.comul_left y
    rw [e]
    rfl

end CatLib.ParityCharacter
