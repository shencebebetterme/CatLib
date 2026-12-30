/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:11:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Multiplication

/-! # Koszul multiplication on a tensor square -/

@[expose] public section
noncomputable section
namespace CatLib.Super
open TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    {p : Module.End k A} {i j : Bool} {a b : A}

theorem HasDegree.tmul (ha : HasDegree p i a) (hb : HasDegree p j b) :
    HasDegree (TensorProduct.map p p) (i ^^ j) (a ⊗ₜ[k] b) := by
  rw [HasDegree,TensorProduct.map_tmul,show p a = _ from ha,show p b = _ from hb]
  cases i <;> cases j <;> simp [BoolSign.oriented, neg_tmul, tmul_neg]

theorem HasDegree.second (hb : HasDegree p j b) (a : A) :
    HasDegree (p.lTensor A) j (a ⊗ₜ[k] b) := by
  rw [HasDegree,LinearMap.lTensor_tmul,show p b = _ from hb]
  cases j <;> simp [BoolSign.oriented, tmul_neg]

variable [NeZero (2 : k)]

@[elab_as_elim] theorem tensor_induction (hp : ∀ x, p (p x) = x)
    {P : A ⊗[k] A → Prop} (x : A ⊗[k] A)
    (add : ∀ a b, P a → P b → P (a+b))
    (homogeneous : ∀ i j a b, HasDegree p i a → HasDegree p j b → P (a ⊗ₜ[k] b)) :
    P x := by
  induction x using TensorProduct.inductionOn with
  | add a b i j => exact add a b i j
  | tmul a b =>
    induction a using degree_induction hp with
    | add a a' i j => rw [add_tmul]; exact add _ _ i j
    | homogeneous i a ha =>
      induction b using degree_induction hp with
      | add b b' l m => rw [tmul_add]; exact add _ _ l m
      | homogeneous j b hb => exact homogeneous i j a b ha hb

/-- Insert the sign for interchanging the middle factors b and c of
(a ⊗ b) (c ⊗ d). -/
def tensorMul (p : Module.End k A) (m : A →ₗ[k] A →ₗ[k] A) :
    A ⊗[k] A →ₗ[k] A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  twist (p.lTensor A) (p.rTensor A) (TensorProduct.map₂ m m)

theorem tensorMul_apply (m : A →ₗ[k] A →ₗ[k] A) (a b c d : A)
    (hb : HasDegree p j b) (hc : HasDegree p i c) :
    tensorMul p m (a ⊗ₜ[k] b) (c ⊗ₜ[k] d) =
      BoolSign.oriented (i && j) (m a c ⊗ₜ[k] m b d) := by
  rw [tensorMul,twist_apply (hb.second a),TensorProduct.map₂_apply_tmul]
  have e : power (p.rTensor A) j (c ⊗ₜ[k] d) = power p j c ⊗ₜ[k] d := by
    cases j <;> simp [power]
  rw [e,hc.power_apply,TensorProduct.map_tmul,sign_map]
  cases i && j <;> simp [BoolSign.oriented, neg_tmul]

end CatLib.Super
