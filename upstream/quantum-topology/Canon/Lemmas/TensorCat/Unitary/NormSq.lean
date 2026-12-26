/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.FurtherNotions.ProperDagger
public import Canon.Lemmas.TensorCat.EndScalar
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
/-! # Squared norms of morphisms out of a simple object -/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory FurtherNotions

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- The squared norm of a morphism `f : A ⟶ Y` for the dagger: the real part of the scalar by
which `f ≫ f†` acts on `A`.  For a simple object `A` it is the real number `r` with
`f ≫ f† = r • 𝟙 A`. -/
noncomputable def daggerNormSq {A Y : C} (f : A ⟶ Y) : ℝ :=
  (endScalar ℂ (f ≫ dagger f)).re

/-- For a morphism `f` out of a simple object `A`, `f ≫ f†` is the multiple of `𝟙 A` by the
squared norm of `f`. -/
theorem comp_dagger_self_eq_daggerNormSq_smul {A Y : C} [Simple A] (f : A ⟶ Y) :
    f ≫ dagger f = (daggerNormSq f : ℂ) • 𝟙 A := by
  have hA := IsLocallyFinite.bijective_algebraMap_end ℂ A
  have h := endScalar_smul_id_eq hA (f ≫ dagger f)
  have h2 : starRingEnd ℂ (endScalar ℂ (f ≫ dagger f)) • 𝟙 A =
      endScalar ℂ (f ≫ dagger f) • 𝟙 A := by
    calc starRingEnd ℂ (endScalar ℂ (f ≫ dagger f)) • 𝟙 A
        = dagger (endScalar ℂ (f ≫ dagger f) • 𝟙 A) := by rw [dagger_smul, dagger_id]
      _ = dagger (f ≫ dagger f) := by rw [h]
      _ = f ≫ dagger f := by rw [dagger_comp, dagger_dagger]
      _ = endScalar ℂ (f ≫ dagger f) • 𝟙 A := h.symm
  have hc : starRingEnd ℂ (endScalar ℂ (f ≫ dagger f)) = endScalar ℂ (f ≫ dagger f) :=
    smul_id_injective ℂ (id_nonzero A) h2
  rw [daggerNormSq, Complex.conj_eq_iff_re.1 hc]
  exact h.symm

/-- The squared norm of `f : A ⟶ Y`, with `A` simple, is the only real number `r` with
`f ≫ f† = r • 𝟙 A`. -/
theorem daggerNormSq_eq_of_comp_dagger_self {A Y : C} [Simple A] {f : A ⟶ Y} {r : ℝ}
    (h : f ≫ dagger f = (r : ℂ) • 𝟙 A) : daggerNormSq f = r := by
  rw [comp_dagger_self_eq_daggerNormSq_smul] at h
  exact Complex.ofReal_injective (smul_id_injective ℂ (id_nonzero A) h)

/-- The squared norm of the zero morphism out of a simple object is `0`. -/
theorem daggerNormSq_zero (A Y : C) [Simple A] : daggerNormSq (0 : A ⟶ Y) = 0 :=
  daggerNormSq_eq_of_comp_dagger_self (by rw [Limits.zero_comp, Complex.ofReal_zero, zero_smul])

variable [IsProperMonoidalDagger C]

end TensorCat
