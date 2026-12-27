/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.CyclicExpansion.EigenMass
public import CatLib.LinearAlgebra.FiniteOrderSpectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Eigenvalue mass and the dimension of a polynomial kernel
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open Finset

/-- Product of the binomials detecting phases within bounded torsion
of the Laurent support. -/
def supportPolynomial (P : ℤ[T;T⁻¹]) (A : ℂˣ) (k : ℤ) (N : ℕ) : Polynomial ℂ :=
  ∏ e ∈ P.coeff.support,
    (Polynomial.X ^ N - Polynomial.C ((A ^ ((e - k) * N) : ℂˣ) : ℂ))

/-- The trace comparison is required on the Galois orbit of the parameter.
The scalar factor records the choice of lift. -/
def IsScaledTrace {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (t : ℕ → ℂˣ → ℂ) (k : ℤ) (r : ℕ) (A : ℂˣ) (U : Module.End ℂ V) (D : ℝ) : Prop :=
  ∀ σ : ℂ ≃ₐ[ℚ] ℂ, t (2 * r) (Units.map (σ : ℂ →* ℂ) A) =
    ((Units.map (σ : ℂ →* ℂ) A ^ k : ℂˣ) : ℂ) * σ (LinearMap.trace ℂ V U) / D

/-- Operators of finite order whose normalised traces have a cyclic expansion: the kernel of the
product of the `U ^ N - A ^ ((e - k) * N)` over the exponents `e` of the polynomial has almost the
dimension of the normalisation times the absolute sum of the coefficients. -/
theorem exists_finrank_ker_aeval {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (k : ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (U : Module.End ℂ V) (D : ℝ), 0 < D → (Module.finrank ℂ V : ℝ) ≤ B * D → IsOfFinOrder U →
        IsScaledTrace t k r A U D →
        ((∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)|) - ε) * D ≤
          Module.finrank ℂ (LinearMap.ker (Polynomial.aeval U (supportPolynomial P A k N))) := by
  classical
  obtain ⟨N, hN, r₀, hmass⟩ := exists_eigenMass h hε B k
  refine ⟨N, hN, r₀, fun r hr A hA V _ _ _ U D hD hB hU ht => ?_⟩
  obtain ⟨o, ho, hUo⟩ := isOfFinOrder_iff_pow_eq_one.mp hU
  let : NeZero o := ⟨ho.ne'⟩
  obtain ⟨b,z,hbz,hz,htr⟩ := finite_order_trace_basis U hUo
  refine le_trans (hmass r hr A hA _ z D hD hB
    (fun i => isOfFinOrder_iff_pow_eq_one.mpr ⟨o,ho,hz i⟩) ?_) (Nat.cast_le.mpr ?_)
  · intro σ
    have eq := htr 1
    simp only [pow_one] at eq
    rw [ht σ,eq,map_sum]
  rw [Nat.card_eq_fintype_card]
  let Q := supportPolynomial P A k N
  let S := {i // ∃ e ∈ P.coeff.support, z i ^ N = ((A ^ ((e-k)*N) : ℂˣ) : ℂ)}
  have hmem (i : S) : b i.val ∈ LinearMap.ker (Polynomial.aeval U Q) := by
    obtain ⟨e,he,hi⟩ := i.property
    rw [LinearMap.mem_ker,Module.End.aeval_apply_of_hasEigenvector (hbz i.val)]
    unfold Q supportPolynomial
    rw [Polynomial.eval_prod,prod_eq_zero he (by simp [hi]),zero_smul]
  have hli : LinearIndependent ℂ (fun i : S => (⟨b i.val, hmem i⟩ :
      LinearMap.ker (Polynomial.aeval U Q))) :=
    LinearIndependent.of_comp (LinearMap.ker (Polynomial.aeval U Q)).subtype
      (b.linearIndependent.comp _ Subtype.val_injective)
  exact hli.fintype_card_le_finrank

end CatLib.CyclicExpansion
