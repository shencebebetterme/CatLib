/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:43:17 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareForget
public import CatLib.Classification.RankFour.FibonacciSquarePerron
public import CatLib.FusionCategory.Grothendieck.BraidedDimension

/-! # The pseudo-unitary braided Fibonacci squares

The Perron dimension picks out the standard Fibonacci square among
the three unbraided products. Its two equal factors give exactly
three unordered choices of braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Square
open CategoryTheory FusionTable
attribute [local instance] classFintype
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

local notation "h₄" => RankFour.Model.fibonacciSquared.table_laws

theorem pseudoUnitary_braided_count : BraidedRealization.pseudoUnitaryCount h₄ = 3 := by
  let q := Quotient.mk tensorRel standardProduct.toRealization
  have diag : (tensorClasses q).IsDiag := by
    change (tensorInvariant standardProduct.toRealization).IsDiag
    rw [standardProduct, product_dimensions]
    exact rfl
  let e : BraidedRealization.DimensionFiber.{1,0} h₄
      (RankFour.Model.fibonacciSquared.table.globalFPDim : ℂ) ≃
      {p : Quotient braidedRel // forgetBraiding p = q} :=
    (Equiv.refl _).subtypeEquiv (fun p => by
      induction p using Quotient.inductionOn with
      | _ P =>
        change TensorCategory.globalDim ℂ P.toRealization.C = _ ↔
          Quotient.mk tensorRel P.toRealization = Quotient.mk tensorRel standardProduct.toRealization
        rw [← P.toRealization.pseudoUnitary_iff, Quotient.eq, Realization.tensorSetoid_iff]
        exact (factors P.toRealization).pseudoUnitary_iff)
  rw [BraidedRealization.pseudoUnitaryCount, Nat.card_congr e, card_braided_fiber, ite_eq_left diag]

end CatLib.Fibonacci.Square
