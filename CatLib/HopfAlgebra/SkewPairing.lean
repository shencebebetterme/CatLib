/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:37:44 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteAntipode
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Transposing a perfect skew pairing of finite Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.SkewPairing
open WithConv Module HopfAlgebra
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k P N : Type*} [Field k] [Ring P] [HopfAlgebra k P] [Ring N] [HopfAlgebra k N]
    [FiniteDimensional k P] (e : N ≃ₐ[k] WithConv (P →ₗ[k] k))

def transpose : P ≃ₗ[k] WithConv (N →ₗ[k] k) :=
  ((Module.evalEquiv k P).trans
    (e.toLinearEquiv.trans (WithConv.linearEquiv k _)).dualMap).trans
    (WithConv.linearEquiv k _).symm

theorem transpose_apply (x : P) (y : N) :
    (transpose e x).ofConv y = (e y).ofConv x := rfl

/-- The second multiplication is paired with the opposite coproduct. -/
def Skew : Prop :=
  ∀ x y, transpose e (x*y) = transpose e y * transpose e x

def opposite (h : Skew e) : P ≃ₐ[k] WithConv (N →ₗ[k] k) := by
  let s := LinearEquiv.ofBijective (antipode k (A := P)) (finite_antipode_bijective k P)
  exact AlgEquiv.ofLinearEquiv (s.trans (transpose e))
    (by
      change transpose e (antipode k 1) = 1
      rw [antipode_one]
      obtain ⟨x,hx⟩ := (transpose e).surjective 1
      have t := h 1 x
      rwa [one_mul,hx,one_mul,eq_comm] at t)
    (fun x y => by
      change transpose e (antipode k (x*y)) = transpose e (antipode k x) * transpose e (antipode k y)
      rw [antipode_mul_antidistrib,h])

end CatLib.SkewPairing
