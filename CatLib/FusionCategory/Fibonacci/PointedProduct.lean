/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:38:31 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.PointedComparison
public import CatLib.FusionCategory.Grothendieck.ProductRealization
public import CatLib.FusionCategory.Deligne.RibbonEquivalence

/-! # The Fibonacci times order-two rule on a Deligne product

The order of the four entries is the one in the rank-four catalog.
The two distinguished subcategories of the product recover the original
categories, and the equivalences respect any given braidings and ribbons.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.PointedFactors
open CategoryTheory MonoidalCategory DeligneTensorProduct FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

/-- The catalog labels are the unit, the nonunit invertible, the mixed
object and the Fibonacci generator, in that order. -/
def pairs : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := ![(0,0),(0,1),(1,1),(1,0)]
  invFun p := if p.1 = 0 then (if p.2 = 0 then 0 else 1) else (if p.2 = 0 then 3 else 2)
  left_inv := by decide
  right_inv := by decide

variable (A : Realization.{1,0,0} ℂ (RankTwo.table_laws 1))
    (B : Realization.{1,0,0} ℂ (RankTwo.table_laws 0))

/-- The canonical numbering of a product of two realizations. -/
def ofProduct : PointedFactors (FusionProduct ℂ A.C B.C) where
  index := pairs.trans (A.exteriorLabels B)
  table := by
    funext i j l
    rw [A.exteriorTable B]
    exact (by decide : ∀ i j l : Fin 4, RankTwo.table 1 (pairs i).1 (pairs j).1 (pairs l).1 *
      RankTwo.table 0 (pairs i).2 (pairs j).2 (pairs l).2 =
        RankFour.Model.fibonacciTimesC2.table i j l) i j l

local notation "P" => ofProduct A B
local notation "S" => factor (P) 1
local notation "T" => factor (P) 0

theorem left_label (i : Fin 2) :
    Nonempty ((leftFactor ℂ A.C B.C).obj (A.labels i).rep ≅
      ((S).simpleEquiv ((P).labels 1 i)).val.rep) := by
  rw [(P).label]
  fin_cases i <;> exact ⟨A.left_iso B _⟩

theorem right_label (j : Fin 2) :
    Nonempty ((rightFactor ℂ A.C B.C).obj (B.labels j).rep ≅
      ((T).simpleEquiv ((P).labels 0 j)).val.rep) := by
  rw [(P).label]
  fin_cases j <;> exact ⟨A.right_iso B _⟩

theorem tensor_left : TensorCategory.IsTensorEquivalent ℂ A.C (S).Category :=
  FusionImage.tensor_factor ℂ (leftFactor ℂ A.C B.C) (leftFullyFaithful ℂ A.C B.C)
    (S) A.labels ((P).labels 1) (left_label A B)

theorem tensor_right : TensorCategory.IsTensorEquivalent ℂ B.C (T).Category :=
  FusionImage.tensor_factor ℂ (rightFactor ℂ A.C B.C) (rightFullyFaithful ℂ A.C B.C)
    (T) B.labels ((P).labels 0) (right_label A B)

variable [BraidedCategory A.C] [BraidedCategory B.C]

theorem braided_left : TensorCategory.IsBraidedEquivalent ℂ A.C (S).Category :=
  FusionImage.braided_factor ℂ (leftFactor ℂ A.C B.C) (leftFullyFaithful ℂ A.C B.C)
    (S) A.labels ((P).labels 1) (left_label A B)

theorem braided_right : TensorCategory.IsBraidedEquivalent ℂ B.C (T).Category :=
  FusionImage.braided_factor ℂ (rightFactor ℂ A.C B.C) (rightFullyFaithful ℂ A.C B.C)
    (T) B.labels ((P).labels 0) (right_label A B)

variable (r : RibbonStructure A.C) (s : RibbonStructure B.C)

theorem ribbon_left : RibbonStructure.EquivalentOver ℂ r
    ((productRibbon ℂ r s).pullback (S).property.ι) :=
  FusionImage.ribbon_factor ℂ (leftFactor ℂ A.C B.C) (leftFullyFaithful ℂ A.C B.C)
    (S) A.labels ((P).labels 1) (left_label A B) r _ (productRibbon_left ℂ r s)

theorem ribbon_right : RibbonStructure.EquivalentOver ℂ s
    ((productRibbon ℂ r s).pullback (T).property.ι) :=
  FusionImage.ribbon_factor ℂ (rightFactor ℂ A.C B.C) (rightFullyFaithful ℂ A.C B.C)
    (T) B.labels ((P).labels 0) (right_label A B) s _ (productRibbon_right ℂ r s)

end CatLib.Fibonacci.PointedFactors
