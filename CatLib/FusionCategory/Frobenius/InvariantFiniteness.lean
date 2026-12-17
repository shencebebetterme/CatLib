/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:42:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrincipalQuotient
public import CatLib.FusionCategory.Frobenius.FiniteInvariant
public import CatLib.FusionCategory.Frobenius.InvariantGeneration

/-! # Finiteness of braid coinvariants over their invariant algebra

Proposition 2.3 for the graded braid coinvariant algebra on an arbitrary
object of a braided fusion category over ℂ. The quotient by its positive
invariants vanishes in high degrees. A single degree cutoff works for the
algebra generators and the module generators for every object.
-/

public section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)

/-- The quotient by all positive-degree invariants has a zero component. -/
theorem exists_zero_positiveQuotient : ∃ t, IsZero (positiveQuotient ℂ X t) :=
  GradedColumn.exists_zero_of_no_invariants (GradedColumn.positive ℂ X) (quotientUnit ℂ X).hom
    (quotientMul_unit ℂ X) (epi_quotientMul ℂ X)
    (fun _ => positiveQuotient_invariants ℂ X) (finiteInvariantProperty C)

/-- The quotient is supported in finitely many degrees. -/
theorem eventually_zero_positiveQuotient : ∃ t, ∀ n ≥ t, IsZero (positiveQuotient ℂ X n) := by
  obtain ⟨t, ht⟩ := exists_zero_positiveQuotient X
  refine ⟨t, fun n hn => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : IsZero (positiveQuotient ℂ X t ⊗ positiveQuotient ℂ X r) :=
    (tensorRight (positiveQuotient ℂ X r)).map_isZero ht
  exact IsZero.of_epi_eq_zero (quotientMul ℂ X t r) (h.eq_zero_of_src _)

/-- One uniform cutoff suffices for all the generating sets of Proposition 2.3. -/
theorem exists_generating_degree :
    ∃ t, Algebra.adjoin ℂ (generatorsBelow ℂ X (𝟙_ C) (t+1)) = ⊤ ∧
      ∀ U : C, Submodule.span (InvariantAlgebra X) (generatorsBelow ℂ X U t) = ⊤ := by
  obtain ⟨t, ht⟩ := exists_zero_positiveQuotient X
  exact ⟨t, adjoin_generatorsBelow ℂ X ht, span_generatorsBelow ℂ X ht⟩

/-- The invariant algebra is finitely generated over ℂ. -/
theorem finiteType_invariants_complex : Algebra.FiniteType ℂ (InvariantAlgebra X) := by
  obtain ⟨t, ht⟩ := exists_zero_positiveQuotient X
  exact finiteType_invariants ℂ X ht

/-- Every multiplicity module is finite over the invariant algebra. -/
theorem finite_columns_complex (U : C) : Module.Finite (InvariantAlgebra X) (ColumnModule X U) := by
  obtain ⟨t, ht⟩ := exists_zero_positiveQuotient X
  exact finite_columns ℂ X ht U

end CatLib.Frobenius.BraidCoinvariants
