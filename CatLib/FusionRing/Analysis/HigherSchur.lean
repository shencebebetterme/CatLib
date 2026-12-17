/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:27:43 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Schur

/-! # Higher Schur tests

The coefficients of positive elements are closed under `fᵢ gᵢ / dᵢ`.
Pairing any iterated product with a character gives an obstruction of
every length `n ≥ 2`. Compare the character inequalities in Etingof,
Nikshych and Ostrik, *On a necessary condition for unitary categorification
of fusion rings*, Theorem 4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped TensorProduct ComplexOrder Classical
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A) {hu : B.IsUnital}
local notation "V" => ℂ ⊗[ℤ] A
local notation "d" => (fun i => (B.fpDim (B.basis i) : ℂ))

/-- Coefficient functions of positive elements in the complexified fusion ring. -/
def PositiveRow (f : I → ℂ) : Prop :=
  let := B.integralStar
  ∃ x : V, ∀ i, (B.basis.baseChange ℂ).repr (star x * x) i = f i

/-- Every one-dimensional character gives a positive row. -/
theorem character_positiveRow (u : B.IsUnital) (χ : A →+* ℂ) :
    B.PositiveRow (fun i => χ (B.basis i)) := by
  let := B.integralStar
  obtain ⟨x,hx⟩ := B.characterVector_positive u ((starRingEnd ℂ).comp χ)
  exact ⟨x,fun i => by rw [← hx,characterVector_coeff,RingHom.comp_apply,← Complex.star_def,star_star]⟩

/-- Positive rows are closed under the dimension-normalized product. -/
theorem positiveRow_mul (h : B.HasDualSchur hu) {f g : I → ℂ}
    (hf : B.PositiveRow f) (hg : B.PositiveRow g) :
    B.PositiveRow (fun i => f i * g i / d i) := by
  let := B.integralStar
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  obtain ⟨z,hz⟩ := h x y
  change B.fourier hu ((B.fourier hu).symm (star x * x) *
    (B.fourier hu).symm (star y * y)) = star z * z at hz
  exact ⟨z,fun i => by rw [← hz,dualConvolution_coeff,hx,hy]⟩

/-- The spectrum of a positive row is nonnegative at any character. -/
theorem positiveRow_eval (u : B.IsUnital) {f : I → ℂ} (hf : B.PositiveRow f) (γ : A →+* ℂ) :
    0 ≤ ∑ i, f i * γ (B.basis i) := by
  let := B.integralStar
  obtain ⟨x,hx⟩ := hf
  simp_rw [← hx]
  rw [← B.complexCharacter_sum,map_mul,B.complexCharacter_star u,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

/-- An iterated convolution with `m` extra factors has denominator `dᵢ^m`. -/
theorem positiveRow_prod (h : B.HasDualSchur hu) {f : I → ℂ} (hf : B.PositiveRow f)
    {J : Type*} [Fintype J] (g : J → I → ℂ) (hg : ∀ j, B.PositiveRow (g j)) :
    B.PositiveRow (fun i => f i * (∏ j, g j i) / d i ^ Fintype.card J) := by
  suffices ∀ s : Finset J, B.PositiveRow (fun i => f i * (∏ j ∈ s, g j i) / d i ^ s.card) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert a s ha ih =>
    have step := B.positiveRow_mul h ih (hg a)
    convert step using 1
    funext i
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ]
    ring

/-- An arbitrary family of `n = |J| + 2` characters obeys the order-`n`
inequality `∑ᵢ ∏ₖ χₖ(bᵢ) / dᵢ^(n−2) ≥ 0`. -/
theorem higherSchur_nonneg (h : B.HasDualSchur hu) {J : Type*} [Fintype J]
    (α β : A →+* ℂ) (χ : J → A →+* ℂ) :
    0 ≤ ∑ i, α (B.basis i) * β (B.basis i) * (∏ j, χ j (B.basis i)) /
      (B.fpDim (B.basis i) : ℂ) ^ Fintype.card J := by
  have row := B.positiveRow_prod h (B.character_positiveRow hu α)
    (fun j i => χ j (B.basis i)) (fun j => B.character_positiveRow hu (χ j))
  apply le_of_le_of_eq (B.positiveRow_eval hu row β)
  exact Finset.sum_congr rfl fun i _ => by ring

end CatLib.BasedRingData
