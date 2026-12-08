/-
Adapted from PaperLib.CategoryTheory.Monoidal.TambaraYamagami (e40841e3).
Released under Apache 2.0. See licenses/PaperLib-LICENSE.
-/
module

public import CatLib.Models.TambaraYamagami.Fusion
public import CatLib.Algebra.Bicharacter
public import Mathlib.Algebra.Field.Basic

/-! # Parameters and recoupling coefficients of Tambara–Yamagami rules -/

@[expose] public section

namespace CatLib.TambaraYamagami

section Parameters

variable {A k : Type*} [AddCommGroup A] [Fintype A] [Field k] {χ : A → A → kˣ}

/-- A Tambara–Yamagami parameter pair `(χ, τ)` over a finite additive commutative group `A` and
field `k` consists of a symmetric non-degenerate bicharacter `χ` and a scalar `τ` satisfying
`|A| * τ ^ 2 = 1`. -/
class IsParameterPair (χ : A → A → kˣ) (τ : k) : Prop extends
    IsNondegenerateBicharacter χ where
  /-- Normalization condition `|A| * τ ^ 2 = 1`. -/
  card_mul_sq : (Fintype.card A : k) * τ ^ 2 = 1

@[simp, grind =] theorem isParameterPair_iff {τ : k} :
    IsParameterPair χ τ ↔
      IsNondegenerateBicharacter χ ∧ (Fintype.card A : k) * τ ^ 2 = 1 :=
  ⟨fun h ↦ ⟨h.toIsNondegenerateBicharacter, h.card_mul_sq⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsNondegenerateBicharacter := h₁, card_mul_sq := h₂ }⟩

theorem IsParameterPair.tau_ne_zero {τ : k} [IsParameterPair χ τ] : τ ≠ 0 := by
  intro hτ; have h := IsParameterPair.card_mul_sq (χ := χ) (τ := τ); simp [hτ] at h

theorem IsParameterPair.card_ne_zero {τ : k} [IsParameterPair χ τ] :
    (Fintype.card A : k) ≠ 0 := by
  intro hc; have h := IsParameterPair.card_mul_sq (χ := χ) (τ := τ); simp [hc] at h

end Parameters

section FSymbolDefs

variable {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]

/-- Normalized Moore–Seiberg `F`-matrix `[F^{x₁, x₂, x₃}_{x₄}]_{p, q}` of the Tambara–Yamagami
associator attached to `(χ, τ)`. Vanishes outside fusion-admissible `6`-tuples. -/
def fSymbol (χ : A → A → kˣ) (τ : k)
    (x₁ x₂ x₃ x₄ p q : Label A) : k :=
  if fusion x₁ x₂ p ≠ 0 ∧ fusion p x₃ x₄ ≠ 0 ∧
      fusion x₂ x₃ q ≠ 0 ∧ fusion x₁ q x₄ ≠ 0 then
    match x₁, x₂, x₃, x₄, p, q with
    | .grp a, .duality, .grp b, .duality, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .grp a, .duality, .grp b, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .duality, .duality, .duality, .grp e, .grp m => τ * (((χ e m)⁻¹ : kˣ) : k)
    | _, _, _, _, _, _ => 1
  else 0

theorem fSymbol_eq_zero_of_fusion_eq_zero (χ : A → A → kˣ) (τ : k)
    {x₁ x₂ x₃ x₄ p q : Label A}
    (h : fusion x₁ x₂ p = 0 ∨ fusion p x₃ x₄ = 0 ∨
      fusion x₂ x₃ q = 0 ∨ fusion x₁ q x₄ = 0) :
    fSymbol χ τ x₁ x₂ x₃ x₄ p q = 0 := by
  rcases h with h₁ | h₂ | h₃ | h₄
  · simp [fSymbol, h₁]
  · simp [fSymbol, h₂]
  · simp [fSymbol, h₃]
  · simp [fSymbol, h₄]

@[simp, grind =] theorem fSymbol_grp_duality_grp_duality
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    fSymbol χ τ (.grp a) .duality (.grp b) .duality .duality .duality =
      ((χ a b : kˣ) : k) := by simp [fSymbol]

@[simp, grind =] theorem fSymbol_duality_grp_duality_grp
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    fSymbol χ τ .duality (.grp a) .duality (.grp b) .duality .duality =
      ((χ a b : kˣ) : k) := by simp [fSymbol]

@[simp, grind =] theorem fSymbol_duality_four_grp_grp
    (χ : A → A → kˣ) (τ : k) (e m : A) :
    fSymbol χ τ .duality .duality .duality .duality (.grp e) (.grp m) =
      τ * (((χ e m)⁻¹ : kˣ) : k) := by simp [fSymbol]

@[simp, grind =] theorem fSymbol_duality_four_grp_duality
    (χ : A → A → kˣ) (τ : k) (e : A) :
    fSymbol χ τ .duality .duality .duality .duality (.grp e) .duality = 0 := by
  simp [fSymbol]

@[simp, grind =] theorem fSymbol_duality_four_duality
    (χ : A → A → kˣ) (τ : k) (q : Label A) :
    fSymbol χ τ .duality .duality .duality .duality .duality q = 0 := by
  simp [fSymbol]

@[simp, grind =] theorem fSymbol_grp_grp_grp
    (χ : A → A → kˣ) (τ : k) (a b c : A) :
    fSymbol χ τ (.grp a) (.grp b) (.grp c) (.grp (a + b + c))
      (.grp (a + b)) (.grp (b + c)) = 1 := by simp [fSymbol, add_assoc]

@[simp, grind =] theorem fSymbol_grp_grp_duality
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    fSymbol χ τ (.grp a) (.grp b) .duality .duality (.grp (a + b)) .duality = 1 := by
  simp [fSymbol]

@[simp, grind =] theorem fSymbol_duality_grp_grp
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    fSymbol χ τ .duality (.grp a) (.grp b) .duality .duality (.grp (a + b)) = 1 := by
  simp [fSymbol]

@[simp, grind =] theorem fSymbol_grp_duality_duality_grp
    (χ : A → A → kˣ) (τ : k) (a c : A) :
    fSymbol χ τ (.grp a) .duality .duality (.grp c) .duality (.grp (c - a)) = 1 := by
  simp [fSymbol]

@[simp, grind =] theorem fSymbol_duality_duality_grp_grp
    (χ : A → A → kˣ) (τ : k) (a c : A) :
    fSymbol χ τ .duality .duality (.grp a) (.grp c) (.grp (c - a)) .duality = 1 := by
  simp [fSymbol]

end FSymbolDefs

end CatLib.TambaraYamagami
