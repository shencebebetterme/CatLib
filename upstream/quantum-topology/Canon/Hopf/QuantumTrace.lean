/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Pivotal elements of a Hopf algebra, and the quantum trace and quantum dimension of its
representations.
-/
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

@[expose] public section
/-! # Pivotal elements, quantum trace and quantum dimension -/

open HopfAlgebra

namespace Hopf

section Pivotal

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A *pivotal element* of a Hopf algebra `A` over `R` with antipode `S`: an element `g` that is
group-like (`Δ g = g ⊗ g`, `ε g = 1`) and whose conjugation is the square of the antipode,
`S (S x) = g * x * g⁻¹` for every `x`. The inverse of a group-like element is its antipode, so
`g⁻¹` is written `S g`. For a ribbon Hopf algebra the balanced element `u v⁻¹` is of this kind;
for an involutory one, `1` is.

Convention: the inverse of a group-like element of a Hopf algebra is its antipode, so `g⁻¹` is written `S g`.

See more: dsps-dualizable-tensor-categories p.85 -/
structure IsPivotalElem (g : A) : Prop where
  /-- `g` is group-like. -/
  isGroupLikeElem : IsGroupLikeElem R g
  /-- The square of the antipode is conjugation by `g`. -/
  antipode_antipode : ∀ x : A, antipode R (antipode R x) = g * x * antipode R g

end Pivotal

section Trace

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V] [Module R V]

/-- The *quantum trace* of an `R`-linear endomorphism `f` of a finite free `R`-module `V` carrying
a representation `ρ` of `A`, taken at an element `g` of `A`: the trace of `ρ g ∘ f`. It is meant
for a pivotal element `g` of a Hopf algebra (for a ribbon Hopf algebra, the balanced element), and
then the functional `x ↦ quantumTraceB ρ g (ρ x)` on `A` is the quantum trace `x ↦ Tr_V (g x)` of the
sources.

Convention: the formula uses no law of `g`, so `g` is any element of an `R`-algebra `A` and `f` any `R`-linear endomorphism; the sources' trace is the value at the element `w` of a spherical Hopf algebra, more generally a group-like `g` whose conjugation is the square of the antipode, and an `A`-linear `f`.

See more: barrett-westbury-pl-invariants p.25 -/
noncomputable def quantumTraceB [Module.Free R V] [Module.Finite R V]
    (ρ : A →ₐ[R] Module.End R V) (g : A) (f : Module.End R V) : R :=
  LinearMap.trace R V (ρ g ∘ₗ f)

end Trace

end Hopf
