/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:48:54 +08:00
-/
module

public import CatLib.FusionCategory.MugerModular
public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.Modular.ProjectiveCongruenceOver
import CatLib.QuantumTopology.Muger
import CatLib.QuantumTopology.DeligneMoments

/-! # Higher Gauss sums under Müger decomposition

Only the first subcategory has to be modular. Its centralizer may be
degenerate, as may the ambient category. The ribbon on each factor is
the restriction of the given one.
-/

public section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical CategoryTheory.Prod
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 275000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    (r : RibbonStructure C) (hs : (S.restrictRibbon r).IsModular k)
local notation "s" => S.restrictRibbon r
local notation "t" => S.centralizer.restrictRibbon r

theorem multiplication_restrictTwist (X : S.Category) (Y : S.centralizer.Category) :
    r.θ.hom.app (S.multiplication.obj (X,Y)) =
      S.multiplication.map ((s).θ.hom.app X ×ₘ (t).θ.hom.app Y) := by
  rw [restrictRibbon_eq_pullback, restrictRibbon_eq_pullback]
  exact (S.multiplication_twist r X Y).symm

variable [Fintype (SimpleClass S.Category)] [Fintype (SimpleClass S.centralizer.Category)]
include hs

/-- Twist and dimension statistics factor through the two full subcategories. -/
theorem muger_sum_twist_dimension {M : Type*} [AddCommMonoid M] (f : k → k → M) :
    (∑ l : SimpleClass C, f (twistScalar k r l) (ribbonSimpleDimensionOver k r l)) =
      ∑ i : SimpleClass S.Category, ∑ j : SimpleClass S.centralizer.Category,
        f (twistScalar k s i * twistScalar k t j)
          (ribbonSimpleDimensionOver k s i * ribbonSimpleDimensionOver k t j) := by
  exact QuantumTopology.sumDeligne (k := k) (T := S.multiplication) s t r
    (QuantumTopology.premodularFactorization S r hs)
    (QuantumTopology.productBraided S.property S.centralizer.property (QuantumTopology.centralizer_eq S))
    (S.multiplication_restrictTwist r) f

/-- Exact common period of the simple twists after Müger splitting. -/
theorem muger_twistLevel :
    ribbonTwistLevelOver k r = Nat.lcm (ribbonTwistLevelOver k s) (ribbonTwistLevelOver k t) := by
  exact QuantumTopology.levelDeligne (k := k) (T := S.multiplication) s t r
    (QuantumTopology.premodularFactorization S r hs)
    (QuantumTopology.productBraided S.property S.centralizer.property (QuantumTopology.centralizer_eq S))
    (S.multiplication_restrictTwist r)

/-- Both signs and all higher integer indices. -/
theorem muger_integerGaussSum (n : ℤ) :
    integerGaussSumOver k r n = integerGaussSumOver k s n * integerGaussSumOver k t n := by
  exact QuantumTopology.gaussDeligne (k := k) (T := S.multiplication) s t r
    (QuantumTopology.premodularFactorization S r hs)
    (QuantumTopology.productBraided S.property S.centralizer.property (QuantumTopology.centralizer_eq S))
    (S.multiplication_restrictTwist r) n

theorem muger_gaussSums :
    positiveGaussSum k r = positiveGaussSum k s * positiveGaussSum k t ∧
      negativeGaussSum k r = negativeGaussSum k s * negativeGaussSum k t :=
  ⟨by simpa only [integerGaussSumOver_one] using S.muger_integerGaussSum r hs 1,
    by simpa only [integerGaussSumOver_neg_one] using S.muger_integerGaussSum r hs (-1)⟩

end CatLib.ClosedSimpleClasses
