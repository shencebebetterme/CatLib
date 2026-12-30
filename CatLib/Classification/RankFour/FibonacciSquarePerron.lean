/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:15:49 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciRepresentatives
public import CatLib.Classification.RankFour.FibonacciSquareClasses
public import CatLib.Classification.RankFour.FibonacciSquareDiagonal

/-! # Identifying two tensor forms of the Fibonacci square

The intrinsic dimension is multiplicative on the concrete products.
It identifies the standard square and the mixed product directly, even
if no braiding has been specified on the category being recognized.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

namespace Fibonacci.Square
attribute [local instance] classFintype

theorem product_globalDim (A B : Fibonacci.RibbonModel) :
    TensorCategory.globalDim ℂ (product A B).C =
      TensorCategory.globalDim ℂ A.C * TensorCategory.globalDim ℂ B.C := by
  let P := factors (product A B).toRealization
  rw [P.globalDim]
  have eq := product_dimensions A B
  change P.dimensions = _ at eq
  unfold SquareFactors.dimensions at eq
  rcases Sym2.eq_iff.mp eq with ⟨e,f⟩|⟨e,f⟩
  · exact congrArg₂ (· * ·) (congrArg Subtype.val e) (congrArg Subtype.val f)
  · rw [mul_comm]
    exact congrArg₂ (· * ·) (congrArg Subtype.val f) (congrArg Subtype.val e)

/-- The Deligne product of the standard Fibonacci and Yang–Lee categories. -/
abbrev mixedModel : RibbonModel := product standardModel yangLeeModel

theorem mixed_globalDim : TensorCategory.globalDim ℂ mixedModel.C = 5 := by
  rw [mixedModel,product_globalDim]
  have h : TensorCategory.globalDim ℂ standardModel.C =
      (5 + (Real.sqrt 5 : ℂ)) / 2 := standard_globalDim
  have l : TensorCategory.globalDim ℂ yangLeeModel.C =
      (5 - (Real.sqrt 5 : ℂ)) / 2 := yangLeeModel_globalDim
  rw [h,l]
  have q := dimension_quad (rankTwoDimension standardModel.toRealization)
  change TensorCategory.globalDim ℂ standardModel.C ^ 2 =
    5 * TensorCategory.globalDim ℂ standardModel.C - 5 at q
  rw [h] at q
  linear_combination -q

/-- The positive tensor form uses the standard Fibonacci category twice. -/
abbrev standardProduct : RibbonModel := product standardModel standardModel

theorem standardProduct_globalDim : TensorCategory.globalDim ℂ standardProduct.C =
    (((2 + Real.goldenRatio) ^ 2 : ℝ) : ℂ) := by
  rw [standardProduct,product_globalDim]
  have h : TensorCategory.globalDim ℂ standardModel.C =
      (5 + (Real.sqrt 5 : ℂ)) / 2 := standard_globalDim
  rw [h]
  simp only [Real.goldenRatio,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

end Fibonacci.Square

namespace Fibonacci.SquareFactors
open Square
attribute [local instance] classFintype
variable {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (P : SquareFactors C)
include P

theorem pseudoUnitary_iff :
    IsPseudoUnitary C ↔ IsTensorEquivalent ℂ C standardProduct.C := by
  rw [isPseudoUnitary_iff_globalDim,P.globalFPDim,
    P.tensor_iff_globalDim (factors standardProduct.toRealization),standardProduct_globalDim]

theorem mixed_iff :
    IsTensorEquivalent ℂ C mixedModel.C ↔ TensorCategory.globalDim ℂ C = 5 := by
  rw [P.tensor_iff_globalDim (factors mixedModel.toRealization),mixed_globalDim]

end Fibonacci.SquareFactors
end CatLib
