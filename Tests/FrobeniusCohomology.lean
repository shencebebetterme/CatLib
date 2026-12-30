/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:51:13 +08:00
-/
import CatLib.FusionCategory.Frobenius.SimpleAdjoint
import CatLib.FusionCategory.Frobenius.CocycleDescent
import CatLib.FusionCategory.Frobenius.VectorPlace
import CatLib.FusionCategory.Frobenius.CurveExpansion
import CatLib.FusionCategory.Frobenius.GeometricQuotient
import CatLib.FusionCategory.Frobenius.FiberSpectra
import CatLib.FusionCategory.Frobenius.CompactCoefficients
import CatLib.FusionCategory.Frobenius.FrobeniusLifts
import CatLib.FusionCategory.Frobenius.ShrinkComparison
import Lean.Util.CollectAxioms

/-! Continuous H¹ on a normal subgroup and semilinear transport of traces. -/

open CatLib.Frobenius.External.Companion Module LinearMap

variable {A B G V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [Group G] [Group.FG G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [NormedField K] {κ : ℂ →+* K} {i : B →* A} {s : G →* B}
  {ρ : Representation ℂ A V}

example (N : NormalInclusion i) (d : DenseRange s) (c : PlaceContinuous κ ρ) (a : A) :
    trace ℂ V (ρ a) - trace ℂ _ ((N.coefficients ρ).z1 κ a) =
      trace ℂ _ ((N.coefficients ρ).h0 a) - trace ℂ _ ((N.coefficients ρ).h1
        (κ := κ) (c.comp N.continuous) a) := by
  have := adicCocycles.finite_of_dense (κ := κ) (α := pull ρ i) d
  exact (N.coefficients ρ).alternating_trace _ a

example (N : NormalInclusion i) (r : (pull ρ i).IsIrreducible) (a : A) :
    ((N.coefficients (ρ.linHom ρ)).h0 a).charpoly = Polynomial.X - 1 :=
  N.adjoint_polynomial r a

open Lean in
run_cmd do
  for name in [``adicCocycles.exact_class, ``adicCocycles.finite_of_dense,
      ``adicCocycles.vanish_of_generators, ``adicCocycles.descend, ``trace_exact_four,
      ``CoefficientAction.alternating_trace, ``CoefficientAction.continuous_h0,
      ``CoefficientAction.continuous_h1, ``NormalInclusion.coefficients,
      ``power_trace_roots, ``multiset_of_powers, ``alternating_roots, ``separate_roots,
      ``adjoint_character, ``NormalInclusion.adjoint_polynomial, ``rigidOn_iff_dimension,
      ``CurveExpansion.cohomology_bound, ``NormalInclusion.character,
      ``NormalInclusion.quotient_continuous, ``PureAt.of_pow, ``NormalInclusion.h0_trivial,
      ``roots_of_character_sum, ``PureAt.split,
      ``finite_coefficients_compact, ``trace_separates_commutant, ``adjoint_projections, ``FiberGroup.extend,
      ``NormalInclusion.inner_trivial, ``CoefficientMap.natural, ``CoefficientMap.surjection,
      ``FiberGroup.base_projections, ``FiberGroup.inflate_injective, ``FiberGroup.restriction_onto,
      ``FiberGroup.exact_first, ``FiberSequence.continuous_zero, ``FiberSequence.continuous_one,
      ``FiberSequence.finite_total, ``FiberSequence.split_character, ``FiberSequence.split_roots,
      ``middleRadius_pow, ``NormalInclusion.compares_of_cover, ``FiberSequence.step,
      ``NormalInclusion.ComparesFirst.lift, ``NormalInclusion.ComparesInvariants.lift,
      ``LeadingTerms.sub, ``LeadingTerms.compare, ``FiberSequence.fixed_roots,
      ``NormalInclusion.Recovers.compares, ``FiberSequence.recover_step,
      ``power_mod_range, ``leading_of_injection, ``FrobeniusMap.mem_range_of_residues,
      ``FrobeniusMap.residue_eigenvector, ``FrobeniusMap.shrink_roots,
      ``FrobeniusMap.recover_of_open, ``FrobeniusMap.compare_of_open,
      ``ArithmeticAction.inclusion, ``vectorPlace_apply, ``continuous_vectorPlace, ``trace_semilinear] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
