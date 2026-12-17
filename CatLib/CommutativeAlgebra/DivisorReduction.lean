/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Restriction of multiplication to a principal divisor -/

@[expose] public section

namespace CatLib

/-- In a domain `R`, multiplication by a nonzero nonunit `q` is injective. After restriction
to the divisor `R/(q)` it loses injectivity. This is the obstruction in Lemma 7.6.2(ii). -/
theorem divisorReduction_loses_injectivity {R : Type*} [CommRing R] [IsDomain R]
    (q : R) (hne : q ≠ 0) (hunit : ¬ IsUnit q) :
    Function.Injective (fun x : R ↦ q * x) ∧
      ¬ Function.Injective
        (fun x : R ⧸ Ideal.span {q} ↦ Ideal.Quotient.mk (Ideal.span {q}) q * x) := by
  refine ⟨fun _ _ h ↦ mul_left_cancel₀ hne h, fun hinj ↦ ?_⟩
  have distinct : (0 : R ⧸ Ideal.span {q}) ≠ 1 :=
    Ideal.Quotient.zero_ne_one_iff.mpr (fun h ↦ hunit (Ideal.span_singleton_eq_top.mp h))
  exact distinct (hinj (by simp))

end CatLib
