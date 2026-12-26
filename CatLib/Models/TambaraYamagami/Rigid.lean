/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Rigidity of categories with the Tambara–Yamagami F-symbols: in a category generated under
finite direct sums by a unital realisation of the Tambara–Yamagami fusion rules with the
standard F-symbols, the object `a⁻¹` is dual to `a` and `m` is dual to itself.

The arithmetic of the duals in the standard F-symbols: the unit label occurs only in the
product of a label with its dual, the four zigzag F-symbols of every label have the inverse
`c_a = 1`, `c_m = τ⁻¹`, and the two rotations of every fusion channel have the same
coefficient (`fSymbol_pivotal`).  Hence such a category has a spherical pivotal structure
(`exists_isSpherical`), and for every square root `δ` of `|A|` one in which the objects `a`
have dimension `1` and the object `m` has dimension `δ` (`exists_isSpherical_dim`).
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
