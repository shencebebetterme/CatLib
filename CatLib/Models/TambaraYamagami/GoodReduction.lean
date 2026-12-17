/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:48:22 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.CategoricalDimension
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.GoodReduction.Away

/-! # Good primes for Tambara–Yamagami categories

The standard symbols have denominators supported on `|A|`. Conversely
the squared norm of the distinguished line is `|A|` in *every* gauge.
Thus the good primes for rigid recoupling forms are exactly `p ∤ |A|`,
including `2` when the group has odd order.

See Tambara and Yamagami, *Tensor Categories with Fusion Rules of
Self-Duality for Finite Abelian Groups* and Etingof and Gelaki,
*Reductions of tensor categories modulo primes*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-- A bicharacter value has order dividing `|A|`. -/
theorem IsSymmetricBicharacter.pow_card {A k : Type*} [AddCommGroup A] [Fintype A]
    [CommMonoid k] (χ : A → A → kˣ) [IsSymmetricBicharacter χ] (a b : A) :
    (χ a b : k) ^ Fintype.card A = 1 := by
  change (character χ a b) ^ Fintype.card A = 1
  rw [← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]

namespace TambaraYamagami
open Label
variable {A : Type} [AddCommGroup A] [DecidableEq A]

/-- The coefficient ring for the symbols only needs `τ`, `χ a b` and `χ a b ⁻¹`. -/
theorem fSymbol_mem {k : Type*} [CommRing k] {χ : A → A → kˣ} {τ : k}
    (T : Subalgebra ℤ k) (ht : τ ∈ T) (h : ∀ a b, (χ a b : k) ∈ T)
    (hi : ∀ a b, ((χ a b)⁻¹ : kˣ).val ∈ T) (a b c d p q : Label A) :
    fSymbol χ τ a b c d p q ∈ T := by
  unfold fSymbol
  split
  · split <;> first | exact T.one_mem | exact h _ _ | exact T.mul_mem ht (hi _ _)
  · exact T.zero_mem

variable [Fintype A] (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]

/-- The chosen rigid form uses the standard alternating entries `1` and `τ`. -/
def rigidForm : (rules A).RigidForm ℂ where
  data := recoupling χ τ
  dual := dual
  invol := dual_dual
  uniqueVac := vacuum_unique
  invertible x := by
    rw [vacuum_forward]
    split <;> simp [IsParameterPair.tau_ne_zero (χ := χ)]
  snake := vacuum_inverse χ τ

/-- Identity comparison with the original model on `Label A`-graded spaces. -/
def presentation : RecouplingPresentation ℂ (Category χ τ) where
  I := Label A
  M := Unit
  rules := rules A
  form := rigidForm χ τ
  equiv := CategoryTheory.Equivalence.refl
  linear := inferInstanceAs ((𝟭 (Category χ τ)).Linear ℂ)
  monoidal := inferInstanceAs (𝟭 (Category χ τ)).Monoidal

include χ in
omit [DecidableEq A] in
/-- Both `τ` and `τ⁻¹ = |A| * τ` are integral away from `|A|`. -/
theorem parameter_mem_integralAway :
    τ ∈ integralAway (Fintype.card A) ∧ τ⁻¹ ∈ integralAway (Fintype.card A) := by
  have ht := IsParameterPair.card_mul_sq (χ := χ) (τ := τ)
  have int : IsIntegral ℤ ((Fintype.card A : ℂ) * τ) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [mul_pow,sq (Fintype.card A : ℂ),mul_assoc,ht,mul_one]
    exact isIntegral_natCast _
  refine ⟨⟨1,by simpa using int⟩,mem_integralAway _ ?_⟩
  rw [← show (Fintype.card A : ℂ) * τ = τ⁻¹ from
    eq_inv_of_mul_eq_one_left (by rw [mul_assoc,← sq,ht])]
  exact int

/-- The standard presentation works simultaneously for all primes `p ∤ |A|`. -/
theorem canSpecialize {p : ℕ} (hp : p.Prime) (nd : ¬ p ∣ Fintype.card A) :
    (rigidForm χ τ).CanSpecialize p := by
  let T := integralAway (Fintype.card A)
  obtain ⟨ht,hti⟩ := parameter_mem_integralAway χ τ
  have h (a b : A) : (χ a b : ℂ) ∈ T :=
    mem_integralAway _ (IsIntegral.of_pow (Fintype.card_pos (α := A))
      (by rw [IsSymmetricBicharacter.pow_card]; exact isIntegral_one))
  have hi (a b : A) : ((χ a b)⁻¹ : ℂˣ).val ∈ T := by
    apply mem_integralAway
    apply IsIntegral.of_pow (Fintype.card_pos (α := A))
    rw [Units.val_inv_eq_inv_val,inv_pow,IsSymmetricBicharacter.pow_card,inv_one]
    exact isIntegral_one
  apply (rigidForm χ τ).canSpecialize_of_integralAway _ _ _ hp nd
  · exact fun a b c d x y => fSymbol_mem T ht h hi a b c d x.1 y.1
  · intro a b c d x y
    exact fSymbol_mem (χ := χ⁻¹) T ht hi (by simpa using h) a b c d x.1 y.1
  · intro x
    change ((recoupling χ τ).F x (dual x) x x (rules A).vacuum (rules A).vacuum)⁻¹ ∈ T
    rw [vacuum_forward]
    split
    · exact hti
    · simp

/-- The categorical criterion `good p ↔ p ∤ |A|` allows arbitrary presentations
on the left. Necessity follows from `FPdim(m)² = |A|` for the extra simple. -/
theorem goodPrime_iff {p : ℕ} (hp : p.Prime) :
    HasRecouplingReduction ℂ (Category χ τ) p ↔ ¬ p ∣ Fintype.card A := by
  refine ⟨fun red => ?_,fun h => ⟨presentation χ τ,canSpecialize χ τ hp h⟩⟩
  have hw : IsWeaklyIntegralFusion (C := Category χ τ) ℂ :=
    ⟨2 * (Fintype.card A : ℤ),by rw [globalFPDim]; push_cast; rfl⟩
  apply red.not_dvd_simple_square hw (X := line χ τ duality)
  rw [line_fpDim,dimension_duality,Real.sq_sqrt (by positivity)]

end TambaraYamagami
end CatLib
