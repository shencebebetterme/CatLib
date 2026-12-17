/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:38:43 +08:00
-/
import CatLib.FusionCategory.Finiteness.RankCriterion

/-! # Clients for the fixed-rank S-unit and field-norm reductions -/

open CatLib CategoryTheory CatLib.FusionCenter

example (n : ℕ) : (rankUnits n).FG := rankUnits_fg n

example (K : Type*) [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))} (h : S.Finite) :
    Group.FG (S.unit K) := SUnits.fg K h

variable {n : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (e : Fin n ≃ SimpleClass C)

include hm in
example : ∃ u ∈ properUnitSolutions (rankUnits n) (Fin n),
    (∀ i, ∃ x : ℝ, 0 < x ∧ ((u i).val.val : ℂ) = x) ∧
    (rankTableCandidates u).Finite ∧ categoryTable ℂ e ∈ rankTableCandidates u := by
  obtain ⟨u,hu,_,member⟩ := modular_table_rank_solution r hm e
  exact ⟨u,hu.1,hu.2,rankTableCandidates_finite _,member⟩

include hm in
example {B : ℕ} (pos : 0 < B)
    (den : IsIntegral ℤ ((B : ℂ) * inverseRibbonDimension r)) :
    categoryTable ℂ e ∈ boundedFusionTables n (B ^ (rankConductor n).totient) := by
  apply modular_table_mem_of_denominator r hm e pos
  rw [div_eq_mul_inv]
  exact den

example {I : Type*} {A : I → Type*} [∀ s, Category* (A s)]
    [∀ s, FusionCategory ℂ (A s)] [∀ s, Fintype (SimpleClass (A s))]
    [∀ s, BraidedCategory (A s)] (u : ∀ s, RibbonStructure (A s))
    (modular : ∀ s, (u s).IsModular ℂ) (labels : ∀ s, Fin n ≃ SimpleClass (A s)) :
    (Set.range fun s => categoryTable ℂ (labels s)).Finite ↔
      ∃ m : ℕ, ∀ s, IsIntegral ℤ ((rankConductor n : ℂ)^m * inverseRibbonDimension (u s)) :=
  finite_modular_tables_iff_uniform_exponent u modular labels

#print axioms SUnits.ker_exponents
#print axioms SUnits.fg
#print axioms rankUnits_fg
#print axioms modular_rank_arithmetic
#print axioms modular_rank_solution
#print axioms exists_modularWeight_inv_eq_globalFPDim
#print axioms rankTableCandidates_finite
#print axioms modular_table_rank_solution
#print axioms finite_tables_of_finite_rows
#print axioms modular_globalFPDim_le_abs_norm
#print axioms modular_table_mem_of_denominator
#print axioms finite_modular_tables_iff_uniform_exponent
#print axioms finite_modular_tables_iff_finite_inverseRibbonDimension
