/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Zigzag coefficients of the standard Tambara–Yamagami F-symbols and their
inverses. For the construction of a spherical structure on the model with
prescribed dimension of the extra object, see
`CatLib.TambaraYamagami.exists_spherical_dimension` in Spherical.lean.
-/
public import CatLib.FusionCategory.FSymbol.Dual
public import CatLib.CategoryTheory.Semisimple.Completeness
public import CatLib.Models.TambaraYamagami.Standard
public import CatLib.TensorCategory.PivotalOfDuals

@[expose] public section
namespace TambaraYamagami

open CategoryTheory MonoidalCategory FSymbol Limits

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]

section Pivotal

variable (χ : A →* A →* kˣ) (τ : k)

omit [Fintype A] in
/-- The zigzag F-symbol `F^{s s* s}_s(1, 1)` of the Tambara–Yamagami F-symbols is inverse to
`c_s`, where `c_a = 1` and `c_m = τ⁻¹`. -/
theorem zigzag_mul_fSymbol (hτ : τ ≠ 0) (s : Option A) :
    (if s = none then τ⁻¹ else 1) *
      fSymbol (fun a b => χ a b) τ s (s.map (·⁻¹)) s s (some 1) (some 1) = 1 := by
  rcases s with _ | a <;> simp [fSymbol, hτ]

omit [Fintype A] in
/-- The zigzag F-symbol `G^{s* s s*}_{s*}(1, 1)` of the inverse associators is inverse to
`c_s`. -/
theorem zigzag_mul_fSymbolInv (hτ : τ ≠ 0) (s : Option A) :
    (if s = none then τ⁻¹ else 1) *
      fSymbolInv (fun a b => χ a b) τ (s.map (·⁻¹)) s (s.map (·⁻¹)) (s.map (·⁻¹)) (some 1)
        (some 1) = 1 := by
  rcases s with _ | a <;> simp [fSymbolInv, hτ]

end Pivotal

end TambaraYamagami
