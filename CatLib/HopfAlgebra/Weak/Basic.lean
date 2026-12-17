/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:03:59 +08:00
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Weak bialgebras and weak Hopf algebras

EGNO Definition 7.23.1 uses compatible algebra and coalgebra structures on
the same vector space. We keep those Mathlib structures and make the weaker
compatibility axioms predicates. In particular, Δ(1) need not equal 1.

The two counital maps use the conventions of (7.92). In a tensor cube the
first two factors are grouped together, as in (Δ ⊗ id)Δ.
-/

@[expose] public section
noncomputable section
namespace CatLib

open TensorProduct
variable (k A : Type*) [Field k] [Ring A] [Algebra k A] [Coalgebra k A]

local notation "Δ" => Coalgebra.comul (R := k) (A := A)
local notation "ε" => Coalgebra.counit (R := k) (A := A)
local notation "μ" => LinearMap.mul' k A

namespace WeakBialgebra

/-- The linear functional sending u ⊗ v to ε(fu)ε(vh) in (7.85). -/
def counitPair (f h : A) : A ⊗[k] A →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂
    ((ε).comp (LinearMap.mul k A f)) ((ε).comp ((LinearMap.mul k A).flip h)))

@[simp] theorem counitPair_tmul (f h u v : A) :
    counitPair k A f h (u ⊗ₜ[k] v) = (ε) (f * u) * (ε) (v * h) := rfl

/-- The target counital map εₜ(h) = ε(1₁ h) 1₂. -/
def target : A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ (ε).rTensor A ∘ₗ
    LinearMap.mul k (A ⊗[k] A) ((Δ) 1) ∘ₗ (TensorProduct.mk k A A).flip 1

/-- The source counital map εₛ(h) = 1₁ ε(h 1₂). -/
def source : A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ (ε).lTensor A ∘ₗ
    (LinearMap.mul k (A ⊗[k] A)).flip ((Δ) 1) ∘ₗ TensorProduct.mk k A A 1

theorem target_apply (x : A) : target k A x =
    TensorProduct.lid k A ((ε).rTensor A ((Δ) 1 * (x ⊗ₜ[k] 1))) := rfl

theorem source_apply (x : A) : source k A x =
    TensorProduct.rid k A ((ε).lTensor A ((1 ⊗ₜ[k] x) * (Δ) 1)) := rfl

end WeakBialgebra

open WeakBialgebra

/-- EGNO (7.83)–(7.85). The two counit identities differ by transposing Δ(g). -/
structure IsWeakBialgebra : Prop where
  comul_mul (x y : A) : (Δ) (x * y) = (Δ) x * (Δ) y
  comul_one_left : (Δ).rTensor A ((Δ) 1) =
    ((Δ) 1 ⊗ₜ[k] 1) * (TensorProduct.assoc k A A A).symm (1 ⊗ₜ[k] (Δ) 1)
  comul_one_right : (Δ).rTensor A ((Δ) 1) =
    (TensorProduct.assoc k A A A).symm (1 ⊗ₜ[k] (Δ) 1) * ((Δ) 1 ⊗ₜ[k] 1)
  counit_mul (f g h : A) : (ε) (f * g * h) = counitPair k A f h ((Δ) g)
  counit_mul_flip (f g h : A) :
    (ε) (f * g * h) = counitPair k A f h (TensorProduct.comm k A A ((Δ) g))

/-- EGNO (7.86)–(7.88). The final identity is S(h) = S(h₁) h₂ S(h₃). -/
structure IsWeakAntipode (S : A →ₗ[k] A) : Prop where
  id_mul_antipode (x : A) : (μ) (S.lTensor A ((Δ) x)) = target k A x
  antipode_mul_id (x : A) : (μ) (S.rTensor A ((Δ) x)) = source k A x
  antipode_mul_id_mul_antipode (x : A) : S x =
    (μ) (TensorProduct.map ((μ) ∘ₗ S.rTensor A) S ((Δ).rTensor A ((Δ) x)))

/-- The full compatibility conditions in EGNO Definition 7.23.1. -/
def IsWeakHopfAlgebra (S : A →ₗ[k] A) : Prop :=
  IsWeakBialgebra k A ∧ IsWeakAntipode k A S

end CatLib
