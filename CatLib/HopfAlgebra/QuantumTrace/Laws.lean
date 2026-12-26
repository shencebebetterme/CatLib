/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Lemmas on pivotal elements of a Hopf algebra and on the quantum trace and the quantum dimension
of its representations.
-/
public import CatLib.HopfAlgebra.QuantumTrace
public import CatLib.HopfAlgebra.Adjoint.Laws
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
/-! # Quantum trace and quantum dimension: first properties -/

open HopfAlgebra

namespace Hopf

/-! ### Pivotal elements -/

section Pivotal

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

namespace IsPivotalElem

variable {g h : A}

/-- The antipode of a pivotal element is a left inverse of it. -/
theorem antipode_mul_cancel (hg : IsPivotalElem R g) : antipode R g * g = 1 :=
  hg.isGroupLikeElem.antipode_mul_cancel

/-- The antipode of a pivotal element is a right inverse of it. -/
theorem mul_antipode_cancel (hg : IsPivotalElem R g) : g * antipode R g = 1 :=
  hg.isGroupLikeElem.mul_antipode_cancel

/-- A pivotal element is a unit. -/
theorem isUnit (hg : IsPivotalElem R g) : IsUnit g :=
  hg.isGroupLikeElem.isUnit

/-- Inverse-free form of the pivotal law: `S (S x) * g = g * x`. -/
theorem antipode_antipode_mul (hg : IsPivotalElem R g) (x : A) :
    antipode R (antipode R x) * g = g * x := by
  rw [hg.antipode_antipode x, mul_assoc, hg.antipode_mul_cancel, mul_one]

/-- The square of the antipode fixes a pivotal element. -/
theorem antipode_antipode_self (hg : IsPivotalElem R g) : antipode R (antipode R g) = g :=
  hg.isGroupLikeElem.antipode_antipode

end IsPivotalElem

end Pivotal

/-! ### Quantum trace and quantum dimension -/

section Basic

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The quantum trace unfolded. -/
theorem quantumTrace_def (ρ : A →ₐ[R] Module.End R V) (g : A) (f : Module.End R V) :
    quantumTraceB ρ g f = LinearMap.trace R V (ρ g ∘ₗ f) := rfl

/-- The quantum trace is homogeneous in the endomorphism. -/
theorem quantumTrace_smul (ρ : A →ₐ[R] Module.End R V) (g : A) (c : R) (f : Module.End R V) :
    quantumTraceB ρ g (c • f) = c * quantumTraceB ρ g f := by
  simp [quantumTraceB, LinearMap.comp_smul]

end Basic

end Hopf
