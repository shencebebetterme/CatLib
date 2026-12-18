/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:47:50 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.Rank
public import CatLib.FusionCategory.Finiteness.ModularBound

/-! # Finiteness for bounded absolute norms and individual coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} (C : I → Type*) [∀ i, Category.{0} (C i)] [∀ i, FusionCategory ℂ (C i)]

/-- Theorem 3.1 with an upper bound on the norm and no sphericality assumption. -/
theorem finite_norm {m : ℕ} (h : ∀ i, ∃ s : ∀ j : SimpleClass (C i),
    j.rep ≅ (doubleDual (C i)).obj j.rep, absNorm (categoricalDimOfIso ℂ s) ≤ m) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  apply finite_tensor_family_of_bounded_dimension ℂ C (D := (m:ℝ)^m)
  intro i
  let := SimpleClass.fintype ℂ (C i)
  obtain ⟨s,hs⟩ := h i
  exact perron_bound s hs

/-- Proposition 3.3 with a nonzero coefficient of bounded absolute value.
The position of the coefficient may depend on the category. -/
theorem finite_coefficient {m : ℕ} (h : ∀ i, ∃ s : ∀ j : SimpleClass (C i),
    j.rep ≅ (doubleDual (C i)).obj j.rep, ∃ j : ℕ, 1 ≤ j ∧
      j ≤ degree (categoricalDimOfIso ℂ s) ∧
      coefficient (categoricalDimOfIso ℂ s) j ∈ Set.Icc 1 m) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal := by
  apply finite_norm C (m := m^m)
  intro i
  let := SimpleClass.fintype ℂ (C i)
  obtain ⟨s,j,hj,jd,lo,hi⟩ := h i
  exact ⟨s,coefficient_bound s hj jd (lo.trans hi) lo hi⟩

end CatLib.Codegree
