/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:13:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Bialgebra

/-! # The super antipode

On odd functions precompose the ordinary antipode with right
translation. In the left convolution identity the two intervening
translations cancel. In the right identity they reduce to the
character on the odd part, which vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra HopfAlgebra Super TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem Super.HasDegree.first {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    {p : Module.End k A} {i : Bool} {a : A} (h : HasDegree p i a) (b : A) :
    HasDegree (p.rTensor A) i (a ⊗ₜ[k] b) := by
  rw [HasDegree,LinearMap.rTensor_tmul,show p a = _ from h]
  cases i <;> simp [BoolSign.oriented,neg_tmul]

namespace ParityCharacter
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (z : ParityCharacter k H)
    [NeZero (2 : k)]
local notation "Δ" => comul (R := k) (A := H)
local notation "ε" => counit (R := k) (A := H)
local notation "S" => antipode k (A := H)
local notation "T" => z.parity.toLinearMap
local notation "R" => z.right.toLinearMap
local notation "L" => z.left.toLinearMap
local notation "P" => TensorProduct.map (T) (T)
local notation "M" => TensorProduct.map (R) (L)
local notation "B" => H ⊗[k] H

def superAntipode : Module.End k H :=
  (S) ∘ₗ (proj (T) false + (R) ∘ₗ proj (T) true)

theorem superAntipode_apply {i : Bool} {a : H} (h : HasDegree (T) i a) :
    z.superAntipode a = power (L) i ((S) a) := by
  simp only [superAntipode,LinearMap.comp_apply,LinearMap.add_apply,h.project]
  cases i <;> simp [power,antipode_right]

theorem superAntipode_degree {i : Bool} {a : H} (h : HasDegree (T) i a) :
    HasDegree (T) i (z.superAntipode a) := by
  rw [superAntipode_apply z h]
  apply z.degree_left
  change z.parity ((S) a) = _
  rw [← antipode_parity,show z.parity a = _ from h,sign_map]

theorem superAntipode_parity (a : H) : z.superAntipode (z.parity a) =
    z.parity (z.superAntipode a) := by
  induction a using degree_induction (p := T) z.parity_parity with
  | add _ _ i j => simp only [map_add,i,j]
  | homogeneous i x h =>
    rw [show z.parity x = _ from h,sign_map]
    exact (z.superAntipode_degree h).symm

private theorem left_product (v : B) :
    TensorProduct.lift z.superMul (z.superAntipode.rTensor H v) =
      LinearMap.mul' k H ((S).rTensor H
        (proj ((T).rTensor H) false v + proj ((T).rTensor H) true ((M) v))) := by
  induction v using tensor_induction (p := T) z.parity_parity with
  | add v w h g => simp only [map_add] at *; rw [h,g]; ac_rfl
  | homogeneous i j a b ha _ =>
    have hr : HasDegree (T) i (z.right a) := by
      change z.parity (z.right a) = _
      rw [parity_right, show z.parity a = _ from ha]
      exact sign_map (R) _ _
    rw [LinearMap.rTensor_tmul,lift.tmul,z.superMul_of_degree (z.superAntipode_degree ha),
      z.superAntipode_apply ha,TensorProduct.map_tmul,(ha.first b).project,
      AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,(hr.first (z.left b)).project]
    cases i <;> simp [power,antipode_right]

theorem superAntipode_left (x : H) :
    TensorProduct.lift z.superMul (z.superAntipode.rTensor H ((Δ) x)) =
      algebraMap k H ((ε) x) := by
  rw [left_product,middle,decompose,mul_antipode_rTensor_comul_apply]

private theorem right_product (v : B) :
    TensorProduct.lift z.superMul (z.superAntipode.lTensor H v) =
      LinearMap.mul' k H ((S).lTensor H
        (proj (P) false v + (R).lTensor H (proj (P) true v))) := by
  induction v using tensor_induction (p := T) z.parity_parity with
  | add v w h g => simp only [map_add] at *; rw [h,g]; ac_rfl
  | homogeneous i j a b ha hb =>
    rw [LinearMap.lTensor_tmul,lift.tmul,z.superMul_of_degree ha,
      z.superAntipode_apply hb,power_left_add,(ha.tmul hb).project,(ha.tmul hb).project]
    cases i ^^ j <;> simp [power,antipode_right]

theorem superAntipode_right (x : H) :
    TensorProduct.lift z.superMul (z.superAntipode.lTensor H ((Δ) x)) =
      algebraMap k H ((ε) x) := by
  rw [right_product]
  induction x using degree_induction (p := T) z.parity_parity with
  | add v w h g => simp only [map_add] at *; rw [← h,← g]; ac_rfl
  | homogeneous i a ha =>
    have h : HasDegree (P) i ((Δ) a) := by
      rw [HasDegree,← comul_parity,show z.parity a = _ from ha,sign_map]
    rw [h.project,h.project]
    cases i
    · simp [mul_antipode_lTensor_comul_apply]
    · have hz := z.vanishes_odd z.point z.point_parity ha
      have he := z.vanishes_odd (Bialgebra.counitAlgHom k H) z.counit_parity ha
      change (ε) a = 0 at he
      simp only [Bool.true_eq_false,ite_false,ite_true,zero_add,← comul_right,
        mul_antipode_lTensor_comul_apply,counit_right,hz,he]

end ParityCharacter
end CatLib
