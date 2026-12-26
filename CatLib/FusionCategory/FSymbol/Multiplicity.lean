/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Fusion multiplicities of the objects of a realisation of multiplicity-free fusion rules.
-/
public import CatLib.FusionCategory.FSymbol.Fusion
public import CatLib.TensorCategory.SimpleClassDuality

@[expose] public section
namespace FSymbol.Realization

open CategoryTheory MonoidalCategory Limits

universe w v u uS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop} (R : Realization k C N)

/-- The basis vector of an admissible channel is not zero. -/
theorem v_ne_zero {s t u : S} (h : N s t u) : R.v s t u ≠ 0 := by
  intro h0
  have h1 := R.coeff_id u
  rw [← R.v_w s t u h, h0, zero_comp, R.coeff_zero] at h1
  exact zero_ne_one h1

end FSymbol.Realization
