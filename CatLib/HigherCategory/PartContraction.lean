/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.SequentialWeakEquivalence
public import CatLib.HigherCategory.SimplexPairs
public import Mathlib
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Prod.Lex
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Category.DeltaGenerated
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Path
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UnitInterval

@[expose] public section
/-! # Simplicial sets that contract to a point -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace HigherCat

section Nerve

variable {C : Type u} [SmallCategory C]

/-- The point of a nerve at an object. -/
def nervePointAt (z : C) : 𝟙_ SSet.{u} ⟶ nerve C where
  app k := ↾fun _ => (Functor.const _).obj z
  naturality k k' θ := by
    ext x
    rfl

/-- The nerve of a category with an initial object contracts to a point. -/
theorem contractsToPoint_nerve_of_isInitial {z : C} (hz : IsInitial z) :
    ContractsToPoint (nerve C) := by
  refine ⟨nervePointAt z, ?_⟩
  have e : toUnit (nerve C) ≫ nervePointAt z = nerveMap ((Functor.const C).obj z) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact homotopyClass_nerveMap_eq
    ({ app := fun c => hz.to c, naturality := fun _ _ _ => hz.hom_ext _ _ } :
      (Functor.const C).obj z ⟶ 𝟭 C)

/-- The chains of a category whose objects all satisfy `P`. -/
def nervePart (P : ObjectProperty C) : (nerve C).Subcomplex where
  obj k := {c | ∀ j, P ((c : ComposableArrows C k.unop.len).obj j)}
  map θ _ hc j := hc (θ.unop.toOrderHom j)

/-- The chains on a class of objects with an initial one contract to a point. -/
theorem contractsToPoint_nervePart (P : ObjectProperty C) {z : C} (hz : P z)
    (h : ∀ c, P c → ∃ f : z ⟶ c, ∀ g : z ⟶ c, g = f) :
    ContractsToPoint (nervePart P : SSet.{u}) := by
  have hI : IsInitial (⟨z, hz⟩ : P.FullSubcategory) :=
    IsInitial.ofUniqueHom (fun c => ObjectProperty.homMk (h c.obj c.property).choose)
      fun c m => ObjectProperty.hom_ext _ ((h c.obj c.property).choose_spec m.hom)
  refine (contractsToPoint_nerve_of_isInitial hI).of_retract
    { app := fun k => ↾fun c => P.lift (c.1 : ComposableArrows C k.unop.len) c.2
      naturality := fun k k' θ => by
        ext c
        rfl }
    (Subfunctor.lift (nerveMap P.ι) (by
      rintro k _ ⟨c, rfl⟩
      exact fun j => ((c : ComposableArrows _ _).obj j).property)) ?_
  ext k c
  rfl

end Nerve

end HigherCat
