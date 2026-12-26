/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Integrals of a finite-dimensional Hopf algebra over a field: existence, uniqueness up to a
scalar, the antipode, the pairing, the distinguished character and unimodularity.
-/
public import CatLib.HopfAlgebra.Integral.Laws
public import CatLib.HopfAlgebra.Radford

@[expose] public section
/-! # Integrals of finite-dimensional Hopf algebras over a field -/

open Coalgebra HopfAlgebra

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### Existence and uniqueness -/

variable (k H) in
/-- A finite-dimensional Hopf algebra over a field has a nonzero left integral in it. -/
theorem exists_isLeftIntegral_ne_zero : ∃ Λ : H, Λ ≠ 0 ∧ IsLeftIntegral k Λ :=
  exists_leftIntegral_ne_zero

variable (k H) in
/-- A finite-dimensional Hopf algebra over a field has a nonzero left integral on it. -/
theorem exists_isLeftIntegralOn_ne_zero : ∃ φ : H →ₗ[k] k, φ ≠ 0 ∧ IsLeftIntegralOn k φ :=
  exists_leftIntegralOn_ne_zero

/-- On a finite-dimensional Hopf algebra over a field, every left integral is a scalar multiple
of a given nonzero one. -/
theorem IsLeftIntegralOn.exists_eq_smul {φ ψ : H →ₗ[k] k} (hφ : IsLeftIntegralOn k φ)
    (h0 : φ ≠ 0) (hψ : IsLeftIntegralOn k ψ) : ∃ c : k, ψ = c • φ :=
  leftIntegralOn_eq_smul h0 hφ hψ

/-! ### The antipode -/

/-! ### The pairing of integrals on `H` with integrals in `H` -/

/-- A nonzero right integral on a finite-dimensional Hopf algebra over a field does not vanish
on a nonzero left integral in it. -/
theorem IsRightIntegralOn.apply_isLeftIntegral_ne_zero {φ : H →ₗ[k] k} {Λ : H}
    (hφ : IsRightIntegralOn k φ) (hφ0 : φ ≠ 0) (hΛ : IsLeftIntegral k Λ) (hΛ0 : Λ ≠ 0) :
    φ Λ ≠ 0 :=
  rightIntegralOn_apply_leftIntegral_ne_zero hφ0 hφ hΛ0 hΛ

/-! ### The distinguished character and unimodularity -/

/-- A nonzero left integral `Λ` in a finite-dimensional Hopf algebra `H` over a field has a
distinguished character: an algebra homomorphism `α : H → k` with `Λ * x = α x • Λ` for all
`x`. -/
theorem IsLeftIntegral.exists_algHom_mul {Λ : H} (hΛ : IsLeftIntegral k Λ) (h0 : Λ ≠ 0) :
    ∃ α : H →ₐ[k] k, ∀ x : H, Λ * x = α x • Λ :=
  exists_algHom_leftIntegral_mul h0 hΛ

/-! ### Radford's formula -/

end Hopf
