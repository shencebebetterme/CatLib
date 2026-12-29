/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:41:43 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareBraided
public import CatLib.FusionCategory.Grothendieck.ProductRealization

/-! # Realizing unordered pairs of Fibonacci forms

Each pair comes from the Deligne product of actual rank-two ribbon
categories. We compute both generator twists on pure pairs and recover
the tensor parameter by forgetting the two choices of braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Square
open CategoryTheory MonoidalCategory FusionTable FusionCenter DeligneTensorProduct RankFour
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

local notation "h₄" => Model.fibonacciSquared.table_laws
abbrev TensorModel := Realization.{1,0,0} ℂ h₄
abbrev BraidedModel := BraidedRealization.{1,0,0} ℂ h₄
abbrev RibbonModel := RibbonRealization.{1,0,0} ℂ h₄

@[instance_reducible]
def classFintype (C : Type 1) [CategoryTheory.Category.{0} C] [FusionCategory ℂ C] :
    Fintype (SimpleClass C) := SimpleClass.fintype ℂ C
attribute [local instance] classFintype

/-- Use the labeling supplied with the realization. -/
def factors (M : TensorModel) : SquareFactors M.C :=
  ⟨M.labels,M.table_eq⟩

def tensorInvariant (M : TensorModel) : Sym2 Dimension := (factors M).dimensions
def canonicalRibbon (M : BraidedModel) : RibbonStructure M.C := (factors M.toRealization).ribbon.some
def braidedInvariant (M : BraidedModel) : Sym2 Twist :=
  (factors M.toRealization).twists (canonicalRibbon M)
def ribbonInvariant (M : RibbonModel) : Sym2 Twist := (factors M.toRealization).twists M.ribbon

theorem braidedInvariant_forget (M : RibbonModel) :
    braidedInvariant M.toBraidedRealization = ribbonInvariant M := by
  unfold braidedInvariant ribbonInvariant
  rw [(factors M.toRealization).uniqueRibbon.elim (canonicalRibbon _) M.ribbon]

/-- The intrinsic dimension determined by one generator twist. -/
def dimensionOfTwist (t : Twist) : Dimension :=
  ⟨2 - (t.val + t.val⁻¹),by
    obtain ⟨M,e⟩ := (Fibonacci.ribbon_classification.exists_iff t.val).mp t.property
    let N := numbering M.toRealization
    rw [← e]
    exact (N.globalDim_of_twist M.ribbon) ▸ N.globalDim_cases⟩

def rankTwoTwist (M : Fibonacci.RibbonModel) : Twist :=
  ⟨Fibonacci.ribbonInvariant M,Fibonacci.ribbon_classification.allowed M⟩

def rankTwoDimension (M : Fibonacci.TensorModel) : Dimension :=
  ⟨Fibonacci.tensorInvariant M,Fibonacci.tensor_classification.allowed M⟩

theorem dimensionOfTwist_eq (M : Fibonacci.RibbonModel) :
    dimensionOfTwist (rankTwoTwist M) = rankTwoDimension M.toRealization :=
  Subtype.ext ((numbering M.toRealization).globalDim_of_twist M.ribbon).symm

theorem dimensions_twists {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (P : SquareFactors C) [BraidedCategory C] (r : RibbonStructure C) :
    P.dimensions = (P.twists r).map dimensionOfTwist := by
  apply Sym2.map.injective Subtype.val_injective
  simp only [SquareFactors.dimensions,SquareFactors.twists,Sym2.map_mk,dimensionOfTwist]
  have e (a) (ha : a = 1 ∨ a = 2) :
      TensorCategory.globalDim ℂ (P.factor a ha).Category =
        2 - (twistScalar ℂ r (P.index a) + (twistScalar ℂ r (P.index a))⁻¹) := by
    rw [← P.factor_twist r a ha]
    exact (P.fibonacci a ha).globalDim_of_twist _
  exact congrArg₂ Sym2.mk (e 1 (.inl rfl)) (e 2 (.inr rfl))

/-- The labels 1 and 2 stand for the first and second generator respectively. -/
def labels : Fin 4 ≃ Fin 2 × Fin 2 :=
  (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.trans (Equiv.prodComm _ _)

theorem table (A B : Fibonacci.TensorModel) :
    categoryTable ℂ (labels.trans (A.exteriorLabels B)) = Model.fibonacciSquared.table := by
  funext i j l
  rw [Realization.exteriorTable]
  exact (by decide : ∀ i j l, RankTwo.table 1 (labels i).1 (labels j).1 (labels l).1 *
    RankTwo.table 1 (labels i).2 (labels j).2 (labels l).2 = Model.fibonacciSquared.table i j l) i j l

/-- A genuine Deligne product with its product ribbon structure. -/
def product (A B : Fibonacci.RibbonModel) : RibbonModel :=
  letI := BraidedFusionCategory.ofExisting ℂ A.C
  letI := BraidedFusionCategory.ofExisting ℂ B.C
  .ofTable ℂ _ (FusionProduct ℂ A.C B.C) _ (table A.toRealization B.toRealization)
    (productRibbon ℂ A.ribbon B.ribbon)

theorem product_twists (A B : Fibonacci.RibbonModel) :
    ribbonInvariant (product A B) = s(rankTwoTwist A,rankTwoTwist B) := by
  let := BraidedFusionCategory.ofExisting ℂ A.C
  let := BraidedFusionCategory.ofExisting ℂ B.C
  have u (M : Fibonacci.RibbonModel) : twistScalar ℂ M.ribbon (M.labels 0) = 1 := by
    let := AdmitsFusion.ofExisting ℂ M.C
    rw [show M.labels 0 = fusionUnitClass ℂ from (numbering M.toRealization).unit]
    exact M.ribbon.isRibbonTwist.1.twistScalar_unit_out ℂ
  apply Sym2.map.injective Subtype.val_injective
  simp only [ribbonInvariant,SquareFactors.twists,Sym2.map_mk]
  have e (i j : Fin 2) := productRibbon_twist ℂ A.ribbon B.ribbon (A.labels i) (B.labels j)
  exact congrArg₂ Sym2.mk
    ((e 1 0).trans (by rw [u,mul_one]; rfl))
    ((e 0 1).trans (by rw [u,one_mul]; rfl))

theorem product_dimensions (A B : Fibonacci.RibbonModel) :
    tensorInvariant (product A B).toRealization =
      s(rankTwoDimension A.toRealization,rankTwoDimension B.toRealization) := by
  have e : tensorInvariant (product A B).toRealization =
      (ribbonInvariant (product A B)).map dimensionOfTwist :=
    dimensions_twists (factors (product A B).toRealization) (product A B).ribbon
  rw [e,product_twists,Sym2.map_mk,dimensionOfTwist_eq,dimensionOfTwist_eq]

end CatLib.Fibonacci.Square
