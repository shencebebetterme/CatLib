/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:08:23 +08:00
-/
module

public import CatLib.Classification.RankFour.Realizations
public import CatLib.Classification.RankFour.AdjointE8.Classification
public import CatLib.Classification.RankFour.RepA4.Tensor.Classes
public import CatLib.Classification.RankFour.RepD10.TensorClasses
public import CatLib.Classification.RankFour.FibonacciSquarePerron
public import CatLib.Classification.PseudoUnitaryCounts

/-!
# Rank-four tensor counts, row by row

The quotient forgets the numbering of the simple objects. For tables
where a pseudo-unitary fiber remains, the coefficient is the exact
number of Galois conjugate dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

/-- Number of tensor classes at the Perron dimension of the given row. -/
abbrev perronCount (m : Model) := Realization.pseudoUnitaryCount m.table_laws

/-- The standard Fibonacci square is the unique pseudo-unitary form. -/
theorem perronCount_square : perronCount .fibonacciSquared = 1 := by
  refine Realization.pseudoUnitaryCount_eq_one
    Fibonacci.Square.standardProduct.toRealization (fun P => ?_)
  let := Fibonacci.Square.classFintype P.C
  exact (Fibonacci.Square.factors P).pseudoUnitary_iff

theorem perronCount_pos (m : Model) : 0 < perronCount m := by
  by_cases ne : m = .fibonacciSquared
  · rw [ne,perronCount_square]
    decide
  exact Realization.pseudoUnitaryCount_pos m.realization
    (Model.pseudoUnitary_conjugate ne m.realization)

/-- Tensor counts independent of the existence of a braiding. -/
def tensorCounts : Model → ℕ
  | .kleinFour => 4
  | .fibonacciTimesC2 => 4
  | .repD10 => 3
  | .adjointSU2Level6 => 2
  | .fibonacciSquared => 3
  | .adjointSU2Level7 => 3
  | .cyclicFour => 4
  | .tambaraYamagamiC3 => 4
  | .evenPartSPrime => 4
  | .repA4 => 2
  | .adjointE8 => 8
  | m => ModelDimension.principalDegree m * perronCount m

theorem tensorCounts_of_rule (m : Model) :
    Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ m.table_laws)) = tensorCounts m := by
  cases m
  case kleinFour => exact congrArg Prod.fst (LowRankModular.counts_of_four_rule 1)
  case fibonacciTimesC2 => exact congrArg Prod.fst (LowRankModular.counts_of_four_rule 3)
  case repD10 => exact RepD10.card_tensor
  case adjointSU2Level6 => exact AdjointSix.tensor_count
  case fibonacciSquared => exact congrArg Prod.fst (LowRankModular.counts_of_four_rule 4)
  case adjointSU2Level7 => exact congrArg Prod.fst (LowRankModular.counts_of_four_rule 2)
  case cyclicFour => exact congrArg Prod.fst (LowRankModular.counts_of_four_rule 0)
  case tambaraYamagamiC3 => exact TambaraYamagami.cyclicThree_card_classes.1
  case evenPartSPrime => exact SPrime.tensor_count
  case repA4 => exact RepA4.card_tensor
  case adjointE8 => exact AdjointE8.tensorCount
  all_goals exact Model.tensor_count_perron (by decide)

theorem counts_of_rule (m : Model) : (entry m).counts = (tensorCounts m, braidedCounts m) :=
  Prod.ext (tensorCounts_of_rule m) (braidedCounts_of_rule m)

/-- Cardinality of the quotient of all rank-four tensor categories. -/
theorem tensor_count : (FusionModel.rankCounts 4).1 =
    41 + 2 * (perronCount .evenPart2D2 + perronCount .haagerupH1 +
      perronCount .nearGroupC3Three + perronCount .nearGroupC3Six) := by
  rw [counts_eq_sum,Prod.fst_sum]
  simp_rw [counts_of_rule]
  rw [← tableOneIndex.sum_comp]
  norm_num [Fin.sum_univ_succ,tableOneIndex,tensorCounts,ModelDimension.principalDegree]
  ring

/-- The known representatives and their conjugates give the lower bound. -/
theorem tensor_count_lower : 49 ≤ (FusionModel.rankCounts 4).1 := by
  have a := perronCount_pos .evenPart2D2
  have b := perronCount_pos .haagerupH1
  have c := perronCount_pos .nearGroupC3Three
  have d := perronCount_pos .nearGroupC3Six
  rw [tensor_count]
  omega

/-- Exactly one tensor class, the mixed Fibonacci square, lies outside
the conjugates of pseudo-unitary realizations. -/
theorem tensorCounts_factor (m : Model) :
    tensorCounts m = ModelDimension.principalDegree m * perronCount m +
      (if m = .fibonacciSquared then 1 else 0) := by
  by_cases eq : m = .fibonacciSquared
  · subst m
    rw [perronCount_square]
    rfl
  rw [ite_eq_right eq,Nat.add_zero,← tensorCounts_of_rule]
  exact Model.tensor_count_perron eq

/-- Integer division also handles the one exceptional class of dimension five. -/
theorem perronCount_eq (m : Model) :
    perronCount m = tensorCounts m / ModelDimension.principalDegree m := by
  rw [tensorCounts_factor]
  by_cases eq : m = .fibonacciSquared
  · subst m
    rw [perronCount_square]
    rfl
  have pos : 0 < ModelDimension.principalDegree m := by cases m <;> decide
  rw [ite_eq_right eq,Nat.add_zero,Nat.mul_div_cancel_left _ pos]

open ModelDimension
open scoped IntermediateField

theorem perron_degree (m : Model) :
    Module.finrank ℚ ℚ⟮(m.table.globalFPDim : ℂ)⟯ = principalDegree m := by
  have hi : IsIntegral ℤ (m.table.globalFPDim : ℂ) :=
    ⟨principal m,principal_monic m,principal_perron m⟩
  rw [← Codegree.degree_finrank hi,← principal_degree]
  change (minpoly ℤ (m.table.globalFPDim : ℂ)).natDegree = _
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic hi) (principal_monic m)
    ((minpoly.irreducible hi).associated_of_dvd (principal_irreducible m)
      (minpoly.isIntegrallyClosed_dvd hi (principal_perron m)))]

end CatLib.RankFour
