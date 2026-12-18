/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:50:09 +08:00
-/
module

public import CatLib.HopfAlgebra.RelativeModular.Pairing

/-! # The twisted Frobenius isomorphism for a map of finite Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExtension
open Coalgebra HopfAlgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {B A : Type*} [Ring B] [Ring A]
    [HopfAlgebra k B] [HopfAlgebra k A] [FiniteDimensional k B] [FiniteDimensional k A]
    (f : B →ₐc[k] A)

/-- The right B-linear maps from A to B. -/
def rightHom : Submodule k (A →ₗ[k] B) where
  carrier := {p | ∀ x b, p (x * f b) = p x * b}
  add_mem' {p q} hp hq x b := by simp [hp x b, hq x b, add_mul]
  smul_mem' a p hp x b := by simp [hp x b]
  zero_mem' x b := by simp

/-- The comparison sends a to the map x ↦ transfer (a x). -/
def compare : A →ₗ[k] rightHom k f :=
  ((transfer k f).compRight k ∘ₗ LinearMap.mul k A).codRestrict _ fun a x b => by
    change transfer k f (a * (x * f b)) = transfer k f (a * x) * b
    rw [← mul_assoc, transfer_right]

theorem compare_bijective : Function.Bijective (compare k f) := by
  have h (x : A) : functional k B (transfer k f x) = functional k A x := by
    simpa using transfer_apply k f x 1
  constructor
  · intro a b hab
    apply separate k A
    intro x
    rw [← h, ← h]
    exact congrArg (fun p : rightHom k f => functional k B (p.val x)) hab
  · intro p
    obtain ⟨a, ha⟩ := (pairing k A).surjective (functional k B ∘ₗ p.val)
    refine ⟨a, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    change transfer k f (a*x) = p.val x
    apply separate k B
    intro b
    rw [transfer_apply, mul_assoc, ← pairing_apply, ha, LinearMap.comp_apply,
      p.property x b]

def comparison : A ≃ₗ[k] rightHom k f :=
  LinearEquiv.ofBijective _ (compare_bijective k f)

theorem comparison_apply (a x : A) :
    (comparison k f a).val x = transfer k f (a*x) := rfl

/-- B-A bilinearity, with the left action on the Hom space twisted by u. -/
def Intertwines (u : B ≃ₐ[k] B) (e : A ≃ₗ[k] rightHom k f) : Prop :=
  (∀ b a x, (e (f b * a)).val x = u b * (e a).val x) ∧
  (∀ a c x, (e (a * c)).val x = (e a).val (c * x))

/-- Fischman–Montgomery–Schneider, the bimodule isomorphism (1.3). -/
theorem twisted : Intertwines k f (beta k f) (comparison k f) := by
  constructor
  · intro b a x
    rw [comparison_apply, comparison_apply, mul_assoc, transfer_left]
  · intro a c x
    rw [comparison_apply, comparison_apply, mul_assoc]

end CatLib.HopfExtension
