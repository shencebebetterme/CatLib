module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Basic.Complex.Basic

/-! # Total positivity of algebraic elements -/

@[expose] public section

namespace CatLib

/-- The algebraic numbers in `k` form the relative algebraic closure of ℚ. Such an
element `x` is totally positive (§7.21.13) if its image under every complex embedding
of this subfield is a strictly positive real number. -/
def IsTotallyPositiveAlgebraic {k : Type*} [Field k] [CharZero k] (x : k) : Prop :=
  ∃ h : x ∈ algebraicClosure ℚ k, ∀ e : algebraicClosure ℚ k →ₐ[ℚ] ℂ,
    ∃ t : ℝ, 0 < t ∧ e ⟨x, h⟩ = (t : ℂ)

end CatLib
