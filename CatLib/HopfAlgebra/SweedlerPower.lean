/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Sweedler powers and the exponent of a bialgebra.
-/
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Convolution

@[expose] public section
/-! # Sweedler powers and exponents -/

open Coalgebra WithConv

namespace Hopf

variable (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The `n`-th *Sweedler power* map `h ↦ h^[n] = ∑ h₍₁₎ h₍₂₎ ⋯ h₍ₙ₎` of a bialgebra: the
`n`-th power of the identity map in the convolution monoid of linear endomorphisms. So the
`0`-th power is `h ↦ ε h • 1` and the first is the identity.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
Convention: any bialgebra over a commutative semiring; `n = 0` gives the convolution unit `h ↦ ε h • 1`. -/
noncomputable def sweedlerPower (n : ℕ) : A →ₗ[R] A :=
  (toConv (LinearMap.id (R := R) (M := A)) ^ n).ofConv

/-- The *exponent* of a bialgebra: the least positive `n` with
`∑ h₍₁₎ h₍₂₎ ⋯ h₍ₙ₎ = ε h • 1` for every `h`, that is, the exponent of the regular
representation. When no such `n` exists the exponent is `0`, standing for infinity. For a group
algebra over a nontrivial ring it is the exponent of the group.

See more: ksz-higher-frobenius-schur-indicators p.15
Convention: Kashina's exponent, by Sweedler powers of the identity, for any bialgebra; Etingof and Gelaki's definition, twisted by the square of the antipode, agrees with it in the involutory case only; infinity is recorded as `0`. -/
noncomputable def exponent : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∀ h : A, sweedlerPower R A n h = counit (R := R) h • (1 : A)}

end Hopf
