/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.OpDuality
public import CatLib.HigherCategory.Discrete
public import CatLib.HigherCategory.Infinity.InvertibleEdge
public import CatLib.HigherCategory.SimplicialSet.EdgeExtension.Basic
public import CatLib.HigherCategory.SimplicialSet.HomSpaceNerve
public import CatLib.HigherCategory.SimplicialSet.KanHomotopy
public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.TwoSquare
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Topology.Category.CompactlyGenerated
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Convenient.ContinuousMapGeneratedBy
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
/-! # Spheres in a Kan complex with trivial loop spaces -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra

noncomputable section

namespace SSet

open KanHomotopy modelCategoryQuillen

variable {K : SSet.{u}}

/-- The contraction of a simplex onto its first vertex. -/
def simplexFromFirst (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app m := ↾fun z => stdSimplex.objMk
    ⟨fun i => if stdSimplex.asOrderHom z.2 i = 0 then 0 else stdSimplex.asOrderHom z.1 i,
      fun i j hij => by
        rcases eq_or_ne (stdSimplex.asOrderHom z.2 i) 0 with hi | hi
        · simp only [hi, if_true]
          exact Fin.zero_le _
        · have hj : stdSimplex.asOrderHom z.2 j ≠ 0 := fun h => hi (le_antisymm
            (((stdSimplex.asOrderHom z.2).monotone hij).trans h.le) (Fin.zero_le _))
          simp only [hi, hj, if_false]
          exact (stdSimplex.asOrderHom z.1).monotone hij⟩
  naturality _ _ _ := rfl

/-- A map out of a simplex is homotopic to the constant map at its first vertex. -/
def firstVertexHomotopy {n : ℕ} (f : Δ[n] ⟶ K) :
    Homotopy (const (f.app _ (stdSimplex.obj₀Equiv.symm 0))) f where
  h := simplexFromFirst n ≫ f
  h₀ := by
    have h : (ι₀ ≫ simplexFromFirst n : Δ[n] ⟶ Δ[n]) = const (stdSimplex.obj₀Equiv.symm 0) := by
      ext m z
      refine stdSimplex.ext _ _ fun i => ?_
      change (if (0 : Fin 2) = 0 then (0 : Fin (n + 1)) else stdSimplex.asOrderHom z i) = 0
      exact if_pos rfl
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) h).trans (const_comp _ _))
  h₁ := by
    have h : (ι₁ ≫ simplexFromFirst n : Δ[n] ⟶ Δ[n]) = 𝟙 _ := by
      ext m z
      refine stdSimplex.ext _ _ fun i => ?_
      change (if (1 : Fin 2) = 0 then (0 : Fin (n + 1)) else stdSimplex.asOrderHom z i) = _
      exact if_neg one_ne_zero
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) h).trans (Category.id_comp _))
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    exact hx.elim

end SSet

end
