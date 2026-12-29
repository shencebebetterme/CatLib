/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:36:07 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.PointedComparison
public import CatLib.FusionCategory.Fibonacci.TensorFactor
public import CatLib.FusionCategory.Deligne.RibbonEquivalence

/-! # Deligne decompositions of the Fibonacci times order-two rule

Multiplication realizes the product decomposition, even for tensor
realizations without extra structures. In a braided or ribbon realization
the same two subcategories recover the corresponding equivalence class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.PointedFactors
open CategoryTheory MonoidalCategory DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {C D : Type 1} [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (P : PointedFactors C) (Q : PointedFactors D)

/-- A tensor decomposition does not require the choice of a braiding. -/
theorem tensor_split : TensorCategory.IsTensorEquivalent ℂ
    (FusionProduct ℂ (P.factor 1).Category (P.factor 0).Category) C := by
  apply P.exact_pair.fibonacci_equivalence P.fibonacci
  intro i j l
  obtain ⟨x,rfl⟩ := P.index.surjective i
  obtain ⟨y,rfl⟩ := P.index.surjective j
  obtain ⟨z,rfl⟩ := P.index.surjective l
  change categoryTable ℂ P.index x y z = categoryTable ℂ P.index y x z
  rw [P.table]
  exact (by decide : ∀ x y z, RankFour.Model.fibonacciTimesC2.table x y z =
    RankFour.Model.fibonacciTimesC2.table y x z) x y z

theorem tensor_iff :
    TensorCategory.IsTensorEquivalent ℂ C D ↔ ∀ a : Fin 2,
      TensorCategory.IsTensorEquivalent ℂ (P.factor a).Category (Q.factor a).Category :=
  ⟨P.tensor_factor Q,fun h => P.tensor_split.symm.trans
    ((tensorCongr (h 1) (h 0)).trans Q.tensor_split)⟩

variable [BraidedCategory C] [BraidedCategory D]

theorem braided_split : TensorCategory.IsBraidedEquivalent ℂ
    (FusionProduct ℂ (P.factor 1).Category (P.factor 0).Category) C := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ⟨P.exact_pair.braidedEquivalence P.central⟩

theorem braided_iff :
    TensorCategory.IsBraidedEquivalent ℂ C D ↔ ∀ a : Fin 2,
      TensorCategory.IsBraidedEquivalent ℂ (P.factor a).Category (Q.factor a).Category :=
  ⟨P.braided_factor Q,fun h => P.braided_split.symm.trans
    ((braidedCongr (h 1) (h 0)).trans Q.braided_split)⟩

theorem ribbon_split (r : RibbonStructure C) :
    RibbonStructure.EquivalentOver ℂ
      (productRibbon ℂ (r.pullback (P.factor 1).property.ι)
        (r.pullback (P.factor 0).property.ι)) r := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact P.exact_pair.ribbonEquivalence P.central r

theorem ribbon_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    RibbonStructure.EquivalentOver ℂ r s ↔ ∀ a : Fin 2,
      RibbonStructure.EquivalentOver ℂ (r.pullback (P.factor a).property.ι)
        (s.pullback (Q.factor a).property.ι) :=
  ⟨P.ribbon_factor Q,fun h => (P.ribbon_split r).symm.trans
    ((ribbonCongr (h 1) (h 0)).trans (Q.ribbon_split s))⟩

end CatLib.Fibonacci.PointedFactors
