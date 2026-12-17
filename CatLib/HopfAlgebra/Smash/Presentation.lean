/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:38:47 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.TensorCategory.Module.LeftActionMonad

/-! # The smash-product presentation (EGNO 7.8.32)

An H-module algebra is a monoid object in Rep(H). Its smash product
has the two canonical algebra maps, the cross relation and the normal
form A ⊗ H. The presentation allows a concrete algebra to be used
directly, for instance the endomorphism algebra in EGNO 7.10.7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct
universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- A realization of the smash product of the internal algebra A by H. -/
structure SmashProductPresentation (A : FiniteModuleRep k H) [MonObj A]
    (B : Type*) [Ring B] [Algebra k B] where
  /-- The map from the underlying algebra of A. -/
  left : A.V →ₗ[k] B
  /-- The algebra map from H. -/
  right : H →ₐ[k] B
  left_one : left (η[A].hom.hom (1 : k)) = 1
  left_mul (a b : A.V) : left (μ[A].hom.hom (a ⊗ₜ[k] b)) = left a * left b
  /-- The cross relation for any tensor expansion of the coproduct. -/
  cross (h : H) (a : A.V) {ι : Type v} (r : Coalgebra.Repr k h ι) :
    right h * left a = ∑ i ∈ r.index, left (A.ρ (r.left i) a) * right (r.right i)
  /-- The ordered products identify the vector space with A ⊗ H. -/
  normal : A.V ⊗[k] H ≃ₗ[k] B
  normal_tmul (a : A.V) (h : H) : normal (a ⊗ₜ[k] h) = left a * right h

end CatLib
