/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.SequentialWeakEquivalence
public import CatLib.HigherCategory.Infinity.LeftStraighten.ContractibleFibres
public import CatLib.HigherCategory.Infinity.SliceLifting
public import CatLib.HigherCategory.SimplicialSet.EdgeExtension.Basic
public import CatLib.HigherCategory.Tangle.Fibration.Trivial
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.ULift
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section
/-! # Comparing the values of left fibrations at a filtered colimit -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {Y Y' S : SSet.{u}} {p : Y ⟶ S} {p' : Y' ⟶ S}

/-- The map of fibres over a point induced by a map over the base. -/
noncomputable abbrev pullbackFibreMap (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) {T : SSet.{u}} (c : T ⟶ S) :
    pullback p c ⟶ pullback p' c :=
  pullback.map p c p' c φ (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hφ.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map of fibres lies over the map. -/
@[reassoc]
theorem pullbackFibreMap_fst (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) {T : SSet.{u}} (c : T ⟶ S) :
    pullbackFibreMap φ hφ c ≫ pullback.fst p' c = pullback.fst p c ≫ φ :=
  pullback.lift_fst _ _ _

/-- The map of fibres lies over the point. -/
@[reassoc]
theorem pullbackFibreMap_snd (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) {T : SSet.{u}} (c : T ⟶ S) :
    pullbackFibreMap φ hφ c ≫ pullback.snd p' c = pullback.snd p c :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

end SSet
