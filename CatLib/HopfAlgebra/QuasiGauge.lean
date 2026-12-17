/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:37:48 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # Gauge equivalences of quasi-bialgebras

In EGNO 5.12.7 one may change both the algebra coordinates and the tensor
comparison. We put the twist on the target, so that restriction of scalars
uses its action as the tensor comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (Q : QuasiBialgebra k A) (R : QuasiBialgebra k B)

/-- An algebra isomorphism identifying the source structure with the
target structure twisted by a normalized invertible tensor. -/
structure GaugeEquiv where
  /-- The underlying change of algebra coordinates. -/
  e : A ≃ₐ[k] B
  /-- The gauge tensor, normalized in both legs. -/
  twist : R.Twist
  counit : ∀ a, R.counit (e a) = Q.counit a
  delta : ∀ a, Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Q.delta a) =
    twist.twistedDelta (e a)
  associator : Algebra.TensorProduct.map e.toAlgHom
    (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) Q.associator.val =
      twist.twistedAssociator.val

/-- A strict isomorphism uses the identity twist. -/
def GaugeEquiv.ofAlgEquiv (e : A ≃ₐ[k] B)
    (hε : ∀ a, R.counit (e a) = Q.counit a)
    (hΔ : ∀ a, Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Q.delta a) = R.delta (e a))
    (hΦ : Algebra.TensorProduct.map e.toAlgHom
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) Q.associator.val = R.associator.val) :
    Q.GaugeEquiv R where
  e := e
  twist := Twist.trivial R
  counit := hε
  delta := by rw [Twist.trivial_twistedDelta]; exact hΔ
  associator := by rw [Twist.trivial_twistedAssociator]; exact hΦ

end CatLib.QuasiBialgebra
