/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Representations of bialgebras and Hopf algebras: homomorphisms, tensor product, dual.
-/
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
/-! # Operations on representations of a Hopf algebra -/

open HopfAlgebra
open scoped TensorProduct

namespace Hopf

section Algebra

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- A linear map `f : V → W` is a *homomorphism of representations* from `ρ` to `σ` (an
intertwiner) when `f ∘ ρ a = σ a ∘ f` for every `a`.

See more: bartlett-thesis-categorical-aspects-tqft p.17 -/
def IsRepHom (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (f : V →ₗ[R] W) : Prop :=
  ∀ a : A, f ∘ₗ ρ a = σ a ∘ₗ f

end Algebra

section Dual

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V]

/-- The *dual* of a representation of a Hopf algebra with antipode `S`: `a` acts on the dual
module of `V` by the transpose of `ρ (S a)`, that is, `(a • φ) v = φ (S a • v)`.

Convention: this is the left dual, defined with the antipode `S`; the right dual, defined with the inverse of `S`, is another representation.

See more: egno-tensor-categories p.112 -/
noncomputable def dualRep (ρ : A →ₐ[R] Module.End R V) :
    A →ₐ[R] Module.End R (Module.Dual R V) :=
  AlgHom.ofLinearMap
    (Module.Dual.transpose (R := R) ∘ₗ ρ.toLinearMap ∘ₗ antipode R)
    (by
      ext φ v
      simp [Module.Dual.transpose_apply])
    (fun a b => by
      ext φ v
      simp [Module.Dual.transpose_apply, antipode_mul_antidistrib])

end Dual

end Hopf
