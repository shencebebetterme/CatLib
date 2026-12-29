/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:36:48 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquare
public import Mathlib.Data.Sym.Sym2

/-! # Three tensor forms of the square of the Fibonacci rule

The roots of `x²−5x+5` are the two possible dimensions of a factor.
For two such roots the sum is determined by the product. Thus the
intrinsic dimension of the whole category recovers the unordered
pair of factors, and determines the linear tensor equivalence class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory ClosedSimpleClasses DeligneTensorProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

namespace Square

/-- Allowed intrinsic dimensions of one rank-two factor. -/
abbrev Dimension := {z : ℂ // z = (5 + (Real.sqrt 5 : ℂ)) / 2 ∨ z = (5 - (Real.sqrt 5 : ℂ)) / 2}

theorem dimension_quad (x : Dimension) : x.val ^ 2 = 5 * x.val - 5 := by
  have e : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5))
  rcases x.property with h|h <;> rw [h] <;> linear_combination e / 4

private theorem sum_product (x y : Dimension) :
    (x.val * y.val + 5) * (x.val + y.val) = 10 * (x.val * y.val) := by
  linear_combination y.val * dimension_quad x + x.val * dimension_quad y

/-- Distinct unordered pairs of allowed dimensions have distinct products. -/
theorem pair_eq_of_mul {x y z w : Dimension} (h : x.val * y.val = z.val * w.val) :
    s(x,y) = s(z,w) := by
  have e := sum_product x y
  rw [h] at e
  have hn : z.val * w.val + 5 ≠ 0 := by
    intro b
    rw [b,zero_mul] at e
    have : (50 : ℂ) = 0 := by linear_combination e + 10 * b
    norm_num at this
  have t := mul_left_cancel₀ hn (e.trans (sum_product z w).symm)
  have u : (x.val - z.val) * (x.val - w.val) = 0 := by
    linear_combination x.val * t - h
  rw [Sym2.eq_iff]
  rcases mul_eq_zero.mp u with p|p
  · exact .inl ⟨Subtype.ext (sub_eq_zero.mp p),Subtype.ext (by linear_combination t - p)⟩
  · exact .inr ⟨Subtype.ext (sub_eq_zero.mp p),Subtype.ext (by linear_combination t - p)⟩

end Square

namespace SquareFactors
open TensorCategory Square
variable {C D : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] [CategoryTheory.Category.{_} D] [FusionCategory ℂ D]
    [Fintype (SimpleClass D)] (P : SquareFactors C) (Q : SquareFactors D)

/-- The two factor dimensions independent of their order. -/
def dimensions : Sym2 Dimension :=
  s(⟨TensorCategory.globalDim ℂ P.first.Category,P.left.globalDim_cases⟩,
    ⟨TensorCategory.globalDim ℂ P.second.Category,P.right.globalDim_cases⟩)

theorem dimensions_eq_of_globalDim (h : TensorCategory.globalDim ℂ C = TensorCategory.globalDim ℂ D) :
    P.dimensions = Q.dimensions := by
  rw [P.globalDim,Q.globalDim] at h
  exact pair_eq_of_mul h

section Standard
variable {A B : Type 1} [CategoryTheory.Category.{0} A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] [CategoryTheory.Category.{0} B] [FusionCategory ℂ B]
    [Fintype (SimpleClass B)] (V : SquareFactors A) (W : SquareFactors B)

theorem braided_swap [BraidedCategory A] :
    IsBraidedEquivalent ℂ (FusionProduct ℂ V.second.Category V.first.Category)
      (FusionProduct ℂ V.first.Category V.second.Category) := by
  let := BraidedFusionCategory.ofExisting ℂ A
  let := ExactFactorization.subBraided V.first
  let := ExactFactorization.subBraided V.second
  exact (isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨braidedSwap ℂ _ _⟩

/-- The two possible matchings lift to linear monoidal equivalences. -/
private theorem tensor_of_eq (h : V.dimensions = W.dimensions) : IsTensorEquivalent ℂ A B := by
  refine V.tensor_product.symm.trans (IsTensorEquivalent.trans ?_ W.tensor_product)
  simp only [dimensions,Sym2.eq_iff,Subtype.mk.injEq] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact tensorCongr ((V.left.tensor_iff W.left).mpr a) ((V.right.tensor_iff W.right).mpr b)
  · obtain ⟨c⟩ := W.braiding
    exact (tensorCongr ((V.left.tensor_iff W.right).mpr a)
      ((V.right.tensor_iff W.left).mpr b)).trans W.braided_swap.isTensorEquivalent

end Standard

/-- Equivalence is determined by the unordered pair of rank-two tensor forms. -/
theorem tensor_iff : IsTensorEquivalent ℂ C D ↔ P.dimensions = Q.dimensions := by
  refine ⟨fun h => P.dimensions_eq_of_globalDim Q h.globalDim_eq,fun h => ?_⟩
  obtain ⟨A,c,f,t,V,e⟩ := P.tensor_model
  obtain ⟨B,d,g,u,W,p⟩ := Q.tensor_model
  rw [P.dimensions_eq_of_globalDim V e.globalDim_eq,Q.dimensions_eq_of_globalDim W p.globalDim_eq] at h
  exact e.trans ((V.tensor_of_eq W h).trans p.symm)

include P Q in
theorem tensor_iff_globalDim :
    IsTensorEquivalent ℂ C D ↔ TensorCategory.globalDim ℂ C = TensorCategory.globalDim ℂ D :=
  ⟨IsTensorEquivalent.globalDim_eq, fun h => (P.tensor_iff Q).mpr (P.dimensions_eq_of_globalDim Q h)⟩

theorem pivotal_iff (p : PivotalStructure C) (q : PivotalStructure D) :
    PivotallyEquivalent ℂ p q ↔ P.dimensions = Q.dimensions := by
  rw [← P.tensor_iff Q]
  refine ⟨fun h => h.tensor,fun h => ?_⟩
  obtain ⟨E,m,_,l⟩ := (isTensorEquivalent_iff ℂ C D).mp h
  let := P.uniquePivot
  exact pivotallyEquivalent_of_unique p q E l

end SquareFactors
end CatLib.Fibonacci
