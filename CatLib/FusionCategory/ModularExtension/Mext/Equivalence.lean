/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Variables
public import CatLib.TensorCategory.Center.CentralizerForget
public import CatLib.FusionCategory.ModularExtension.Mext.CanonicalAlgebra
public import CatLib.FusionCategory.ModularExtension.Sixteen.DiagonalBoson
public import CatLib.TensorCategory.CentralizeSum
public import CatLib.TensorCategory.FreeModule.Retract
public import CatLib.TensorCategory.ModularDeligneProduct
public import CatLib.TensorCategory.RankBound
public import CatLib.FusionCategory.Unitarity.Lifting.CStarOfPositive
public import CatLib.Models.GradedVec.Scalar.CenterLift
public import CatLib.FusionCategory.ModularExtension.EquivalentExtension
public import CatLib.TensorCategory.InternalHom
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Rotate
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.CategoryTheory.Coherence
public import Mathlib.Tactic.FinCases

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # Equivalent extensions from a boson of the centralizer of the central functor -/

universe v v₁ u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal Idempotents

namespace CatLib.TensorCategory

namespace ProjMod

variable {P : Type u₄} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P] {L : P}
  [MonObj L] [IsCommMonObj L]

/-- The tensorator of the central functor lies over that of the free module functor. -/
theorem forget_map_μ_central (X Y : P) :
    (Center.forget (ProjMod L)).map (μ (central L) X Y) = μ (free L) X Y := by
  apply Karoubi.Hom.ext
  change (𝟙 _ ≫ 𝟙 _) ≫ μ (FreeMod.free L) X Y = 𝟙 _ ≫ μ (FreeMod.free L) X Y
  rw [Category.id_comp]

/-- The unit morphism of the central functor lies over that of the free module functor. -/
theorem forget_map_ε_central :
    (Center.forget (ProjMod L)).map (ε (central L)) = ε (free L) := by
  apply Karoubi.Hom.ext
  change (𝟙 _ ≫ 𝟙 _) ≫ ε (FreeMod.free L) = 𝟙 _ ≫ ε (FreeMod.free L)
  rw [Category.id_comp]

end ProjMod

end CatLib.TensorCategory
