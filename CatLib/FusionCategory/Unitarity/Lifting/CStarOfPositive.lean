/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The fusion categories with a positive proper monoidal dagger are the unitary fusion categories.
-/
public import CatLib.FusionCategory.Unitarity.CStar.OfPositive
public import CatLib.FusionCategory.Unitarity.Linear.Positive

@[expose] public section
open CatLib
/-! # A proper monoidal dagger is that of a unitary fusion category if and only if it is positive -/

universe v u

open CategoryTheory MonoidalCategory CatLib.TensorCategory DaggerCategory

section Proper

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] [IsProperDagger C] [UnitaryMonoidalCategory C]

/-- A positive proper monoidal dagger of a fusion category is C*-positive: every `f ≫ f†` is
`g ≫ g†` for an endomorphism `g`. -/
theorem CatLib.TensorCategory.isCStarPositive_of_isPositiveDagger (h : IsPositiveDagger C) :
    IsCStarPositive C :=
  haveI := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  isCStarPositive_of_forall_simple_nonneg IsProperDagger.eq_zero_of_dagger_comp_self
    fun S _ Y u => by
      rw [daggerInner_re_eq_of_comp_dagger_self (comp_dagger_self_eq_daggerNormSq_smul u)]
      rcases eq_or_ne u 0 with rfl | hu
      · exact (daggerNormSq_zero S Y).ge
      · exact (h.daggerNormSq_pos hu).le

/-- A fusion category with a positive proper monoidal dagger is a unitary fusion category. -/
theorem CatLib.TensorCategory.isUnitaryFusion_of_isPositiveDagger (h : IsPositiveDagger C) :
    IsUnitaryFusion C :=
  { toPositiveDagger := { cstarPositive := isCStarPositive_of_isPositiveDagger h }
    toUnitaryMonoidalCategory := inferInstance }

end Proper
