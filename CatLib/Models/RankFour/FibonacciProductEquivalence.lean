/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:59:59 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareDiagonal
public import CatLib.Classification.RankFour.FibonacciSquareRepresentatives
public import CatLib.Models.RankFour.FibonacciProductUnitary

/-! # Comparing the recoupling model with the ordinary Fibonacci square

The two original generator twists identify the recoupling model as a
ribbon category. The intrinsic dimension identifies its underlying
tensor class among all realizations, including the other Galois forms.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FibonacciProduct
open CategoryTheory MonoidalCategory FusionCenter
open Fibonacci (standardModel SquareFactors)
open Fibonacci.Label
attribute [local instance] Abelian.hasFiniteBiproducts Fibonacci.Square.classFintype
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def realization : Fibonacci.Square.RibbonModel :=
  .ofTable ℂ _ Category indices table ribbon

theorem twist_scalar (i : Fin 4) :
    twistScalar ℂ ribbon (indices i) = (twist (labels i) : ℂ) := by
  let := BraidedFusionCategory.ofExisting ℂ Category
  let e : (indices i).rep ≅ (show Category from GradedVec.line ℂ (labels i)) :=
    SimpleClass.repOfIso (GradedVec.line ℂ (labels i))
  refine twistScalar_of_iso (k := ℂ) (C := Category) ribbon _ e ?_
  apply FusionChannels.from_line_ext
  rfl

/-- This is the square of the standard Fibonacci orientation. -/
theorem standard_twists :
    Fibonacci.Square.ribbonInvariant realization =
      s(Fibonacci.Square.rankTwoTwist standardModel,Fibonacci.Square.rankTwoTwist standardModel) := by
  apply Sym2.map.injective Subtype.val_injective
  simp only [Fibonacci.Square.ribbonInvariant,SquareFactors.twists,Sym2.map_mk]
  have f : (Fibonacci.Square.rankTwoTwist standardModel).val = (Fibonacci.twist tau : ℂ) :=
    Fibonacci.standard_twist
  rw [f]
  refine congrArg₂ Sym2.mk ((twist_scalar 1).trans ?_) ((twist_scalar 2).trans ?_)
  · change (Fibonacci.twist tau : ℂ) * 1 = _
    exact mul_one _
  · change 1 * (Fibonacci.twist tau : ℂ) = _
    exact one_mul _

/-- The graded-line model and the matrix Deligne product are ribbon equivalent. -/
theorem ribbon_equivalence :
    TensorCategory.IsRibbonEquivalent ℂ ribbon.θ
      (Fibonacci.Square.product standardModel standardModel).ribbon.θ :=
  (FusionTable.RibbonRealization.ribbonSetoid_iff realization _).mp
    ((Fibonacci.Square.ribbon_classification.equiv_iff _ _).mpr
      (standard_twists.trans (Fibonacci.Square.product_twists _ _).symm))

/-- The Hilbert category has the underlying tensor class of the standard square. -/
theorem unitary_tensor_equivalence :
    TensorCategory.IsTensorEquivalent ℂ unitaryModel.Category
      (Fibonacci.Square.product standardModel standardModel).C := by
  have h : TensorCategory.IsTensorEquivalent ℂ unitaryModel.Category Category :=
    (TensorCategory.isTensorEquivalent_iff ℂ _ _).mpr
      ⟨unitaryModel.tensorEquivalence,inferInstance,inferInstance,inferInstance⟩
  let := (show SquareFactors Category from ⟨indices,table⟩).uniquePivot
  exact h.trans ((TensorCategory.IsBraidedEquivalent.isTensorEquivalent)
    ((ribbon.ribbon_iff_braided_of_unique_pivot ℂ _).mp ribbon_equivalence))

/-- Exactly one of the three tensor classes is pseudo-unitary. -/
theorem pseudoUnitary_iff {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    (h : Model.fibonacciSquared.Represents C) :
    IsPseudoUnitary C ↔ TensorCategory.IsTensorEquivalent ℂ C Category := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨P⟩ := SquareFactors.of_model h
  let Q : SquareFactors Category := ⟨indices,table⟩
  rw [P.tensor_iff_globalDim Q,(isPseudoUnitary_iff_globalDim Category).mp pseudoUnitary,
    isPseudoUnitary_iff_globalDim,P.globalFPDim,Q.globalFPDim]

end CatLib.RankFour.FibonacciProduct
