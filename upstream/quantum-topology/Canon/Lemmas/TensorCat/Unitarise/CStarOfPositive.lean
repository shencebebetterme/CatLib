/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The fusion categories with a positive proper monoidal dagger are the unitary fusion categories.
-/
public import Canon.Lemmas.TensorCat.CStar.OfPositive
public import Canon.Lemmas.TensorCat.Unitary.Positive

@[expose] public section
/-! # A proper monoidal dagger is that of a unitary fusion category if and only if it is positive -/

universe v u

open CategoryTheory MonoidalCategory FurtherNotions TensorCat DaggerCategory

section Proper

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsProperMonoidalDagger C]

/-- A positive proper monoidal dagger of a fusion category is C*-positive: every `f ≫ f†` is
`g ≫ g†` for an endomorphism `g`. -/
theorem TensorCat.isCStarPositive_of_isPositiveDagger (h : IsPositiveDagger C) :
    IsCStarPositive C :=
  isCStarPositive_of_forall_simple_nonneg IsProperMonoidalDagger.eq_zero_of_dagger_comp_self
    fun S _ Y u => by
      rw [daggerInner_re_eq_of_comp_dagger_self (comp_dagger_self_eq_daggerNormSq_smul u)]
      rcases eq_or_ne u 0 with rfl | hu
      · exact (daggerNormSq_zero S Y).ge
      · exact (h.daggerNormSq_pos hu).le

/-- A fusion category with a positive proper monoidal dagger is a unitary fusion category. -/
theorem FurtherNotions.isUnitaryFusion_of_isPositiveDagger (h : IsPositiveDagger C) :
    IsUnitaryFusion C :=
  { ‹IsProperMonoidalDagger C› with
    exists_comp_dagger_eq := fun f => isCStarPositive_of_isPositiveDagger h f }

end Proper
