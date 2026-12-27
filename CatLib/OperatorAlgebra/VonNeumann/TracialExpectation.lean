/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.Subfactor.VonNeumann
public import CatLib.OperatorAlgebra.VonNeumann.SimpleFactor

@[expose] public section

/-! # Trace-preserving expectations and finite bases

The ambient trace only needs to restrict to a faithful tracial state on
the factor. Normality on a finite factor then follows by uniqueness. -/

open scoped ComplexOrder ComplexConjugate ENNReal

namespace LinearMap

/-- Normalization, cyclicity and strict positivity suffice for a tracial
state. The imaginary parts of the positive squares at `x + 1` and
`x + I • 1` give the two components of the adjoint identity. -/
theorem isFaithfulTracialState_of_pos {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (φ : A →ₗ[ℂ] ℂ) (hu : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) (hp : ∀ a, a ≠ 0 → 0 < φ (star a * a)) :
    φ.IsFaithfulTracialState := by
  refine ⟨hu, htr, fun x => ?_, hp⟩
  have hi : ∀ a, (φ (star a * a)).im = 0 := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · exact (Complex.nonneg_iff.mp (hp a ha).le).2.symm
  have hi₁ := hi (x + 1)
  have hi₂ := hi (x + Complex.I • (1 : A))
  simp only [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul,
    mul_add, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, map_add, map_smul, hu,
    smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.one_im] at hi₁ hi₂
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith [hi x]
  · rw [Complex.conj_im]
    linarith [hi x]

end LinearMap

namespace CatLib.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → H →L[ℂ] H}

/-- A trace-preserving conditional expectation. The linearity and
positivity hypotheses on the trace refer only to the larger algebra. -/
structure IsConditionalExpectation (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) : Prop where
  faithful : ∃ f : M.toStarSubalgebra →ₗ[ℂ] ℂ,
    f.IsFaithfulTracialState ∧ ∀ x : M.toStarSubalgebra, f x = τ x
  isExpectation : IsExpectation N M E
  preserves : ∀ x ∈ M, τ (E x) = τ x

theorem IsConditionalExpectation.map_eq (h : IsConditionalExpectation N M τ E)
    {x : H →L[ℂ] H} (hx : x ∈ M) : τ (E x) = τ x := h.preserves x hx

theorem IsExpectation.isConditionalExpectation (h : IsExpectation N M E) (ht : M.IsTrace τ)
    (hpres : ∀ x ∈ M, τ (E x) = τ x) : IsConditionalExpectation N M τ E :=
  ⟨⟨ht.toLinearMap, ht.faithful, fun _ => rfl⟩, h, hpres⟩

/-- A finite Pimsner–Popa basis of a finite index II₁ inclusion. -/
structure IsPimsnerPopaBasis (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) {ι : Type*} [Fintype ι] (b : ι → H →L[ℂ] H) : Prop where
  isIIOneFactor_left : N.IsIIOneFactor
  isIIOneFactor_right : M.IsIIOneFactor
  le : N ≤ M
  jonesIndex_ne_top : VonNeumannAlgebra.jonesIndex N M ≠ ⊤
  isConditionalExpectation : IsConditionalExpectation N M τ E
  isQuasiBasis : IsQuasiBasis M E b

theorem IsQuasiBasis.isPimsnerPopaBasis {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (hE : IsConditionalExpectation N M τ E) :
    IsPimsnerPopaBasis N M τ E b :=
  ⟨hN, hM, hE.isExpectation.le, hfin, hE, hb⟩

end CatLib.Subfactor
