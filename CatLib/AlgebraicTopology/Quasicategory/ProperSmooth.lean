/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.FullyDualizable
public import CatLib.CategoryTheory.InfinityTwo.Basic
public import CatLib.HigherCategory.Infinity.Simplices
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import CatLib.HigherCategory.KanEdge
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.AlgebraicTopology.ModelCategory.Cylinder
public import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.CatEnriched
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax
public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Enriched.FunctorCategory
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Localization.Resolution
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Square
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.ULift
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.CWComplex.Abstract.Basic
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Category.CompactlyGenerated
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Convenient.ContinuousMapGeneratedBy
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Path
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.VectorBundle.Constructions

@[expose] public section
/-! # Proper and smooth maps of simplicial sets -/

universe u

open CategoryTheory Limits Simplicial

namespace SSet

namespace OverPushforward

variable {A B : SSet.{u}} (p : A ⟶ B) (X : Over A)

/-- The maps `K → p_* X`: pairs of `b : K → B` and a map `K ×_B A → X` over `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
abbrev Sect (K : SSet.{u}) : Type u :=
  Σ b : K ⟶ B, (Over.pullback p).obj (Over.mk b) ⟶ X

variable {p X}

/-- Restriction of a section along `c : K' → K`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def Sect.pre {K K' : SSet.{u}} (c : K' ⟶ K) (x : Sect p X K) : Sect p X K' :=
  ⟨c ≫ x.1,
    (Over.pullback p).map (Over.homMk c rfl : Over.mk (c ≫ x.1) ⟶ Over.mk x.1) ≫ x.2⟩

/-- Evaluation of a section `x` of `p_* X` over `K` at a point `(c, a)` of `K ×_B A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def eval {K L : SSet.{u}} (x : Sect p X K) (c : L ⟶ K) (a : L ⟶ A)
    (h : c ≫ x.1 = a ≫ p) : L ⟶ X.left :=
  pullback.lift c a h ≫ x.2.left

/-- The section of `p_* X` over `y : K → Y` given by `f : p^* Y → X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def mkSect {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) {K : SSet.{u}}
    (y : K ⟶ Y.left) : Sect p X K :=
  ⟨y ≫ Y.hom, (Over.pullback p).map (Over.homMk y rfl : Over.mk (y ≫ Y.hom) ⟶ Y) ≫ f⟩

/-- Definition obligation of `OverPushforward.left`, `OverPushforward.toLeft`,
`OverPushforward.homEquiv` and `SSet.pushforward`: sections are equal when their maps to
`B` agree and the maps over `A` agree after transport.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma Sect.ext {K : SSet.{u}} {x y : Sect p X K} (h : x.1 = y.1)
    (h' : x.2 = (Over.pullback p).map (eqToHom (by rw [h])) ≫ y.2) : x = y := by
  obtain ⟨b, s⟩ := x
  obtain ⟨b', s'⟩ := y
  dsimp at h
  subst h
  dsimp only at h'
  rw [h', eqToHom_refl]
  exact Sigma.ext rfl (heq_of_eq (by rw [CategoryTheory.Functor.map_id, Category.id_comp]))

/-- Definition obligation of `OverPushforward.left` (`map_id`): restriction along the
identity.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma Sect.pre_id {K : SSet.{u}} (x : Sect p X K) : x.pre (𝟙 K) = x :=
  Sect.ext (Category.id_comp _) (by
    dsimp [pre]
    congr 1)

/-- Definition obligation of `OverPushforward.left` (`map_comp`): restriction along a
composite.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma Sect.pre_comp {K K' K'' : SSet.{u}} (c : K' ⟶ K) (d : K'' ⟶ K') (x : Sect p X K) :
    x.pre (d ≫ c) = (x.pre c).pre d :=
  Sect.ext (Category.assoc _ _ _) (by
    dsimp [pre]
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 2)

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`: every map
`Δ[m] → Δ[n]` is `stdSimplex.map` of a map of `SimplexCategory`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma stdSimplex_map_objEquiv {m n : SimplexCategory}
    (c : stdSimplex.obj m ⟶ stdSimplex.obj n) :
    SSet.stdSimplex.map (stdSimplex.objEquiv (yonedaEquiv c)) = c := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_map, Equiv.symm_apply_apply]

/-- Definition obligation of `OverPushforward.counit`, `OverPushforward.toHom` and
`OverPushforward.homEquiv`: maps of simplicial sets agreeing on every simplex
`Δ[n] → S` are equal.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma hom_ext' {S T : SSet.{u}} {φ ψ : S ⟶ T}
    (h : ∀ (n : SimplexCategory) (w : stdSimplex.obj n ⟶ S), w ≫ φ = w ≫ ψ) :
    φ = ψ := by
  ext n z
  have := congrArg yonedaEquiv (h n.unop (yonedaEquiv.symm z))
  rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at this

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`:
congruence for `eval`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma eval_congr {K L : SSet.{u}} {x x' : Sect p X K} {c c' : L ⟶ K} {a a' : L ⟶ A}
    (hx : x = x') (hc : c = c') (ha : a = a') (h : c ≫ x.1 = a ≫ p) :
    eval x c a h = eval x' c' a' (by subst hx hc ha; exact h) := by
  subst hx hc ha
  rfl

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`:
evaluation of a restricted section.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma eval_pre {K K' L : SSet.{u}} (x : Sect p X K) (c : K' ⟶ K) (d : L ⟶ K') (a : L ⟶ A)
    (h : d ≫ (x.pre c).1 = a ≫ p) :
    eval (x.pre c) d a h = eval x (d ≫ c) a (by rw [Category.assoc]; exact h) := by
  dsimp [eval, Sect.pre]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc] <;>
    repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_fst] |
      erw [pullback.lift_snd_assoc] | erw [pullback.lift_snd])
  all_goals exact congrArg (d ≫ ·) (Over.homMk_left _ _)

/-- Definition obligation of `OverPushforward.counitLeft`: precomposition with an
evaluation.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma comp_eval {K L L' : SSet.{u}} (x : Sect p X K) (c : L ⟶ K) (a : L ⟶ A)
    (h : c ≫ x.1 = a ≫ p) (d : L' ⟶ L) :
    d ≫ eval x c a h = eval x (d ≫ c) (d ≫ a) (by simp only [Category.assoc, h]) := by
  dsimp [eval]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc] <;>
    repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_fst] |
      erw [pullback.lift_snd_assoc] | erw [pullback.lift_snd])

/-- Definition obligation of `OverPushforward.counit`: an evaluation lies over the given
point of `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma eval_hom {K L : SSet.{u}} (x : Sect p X K) (c : L ⟶ K) (a : L ⟶ A)
    (h : c ≫ x.1 = a ≫ p) : eval x c a h ≫ X.hom = a := by
  rw [eval, Category.assoc, Over.w x.2]
  exact pullback.lift_snd _ _ _

/-- Definition obligation of `OverPushforward.toLeft`: restriction of `mkSect f y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma pre_mkSect {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) {K K' : SSet.{u}}
    (y : K ⟶ Y.left) (c : K' ⟶ K) : (mkSect f y).pre c = mkSect f (c ≫ y) :=
  Sect.ext (Category.assoc _ _ _).symm (by
    dsimp [Sect.pre, mkSect]
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 2)

/-- Definition obligation of `SSet.pushforward` (through `toHom_naturality`):
`mkSect` of a composite with `p^* k`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma mkSect_comp {Y Y' : Over B} (k : Y' ⟶ Y) (f : (Over.pullback p).obj Y ⟶ X)
    {K : SSet.{u}} (y : K ⟶ Y'.left) :
    mkSect ((Over.pullback p).map k ≫ f) y = mkSect f (y ≫ k.left) :=
  Sect.ext (by simp only [mkSect, Category.assoc, Over.w]) (by
    dsimp [mkSect]
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 2
    ext : 1
    simp only [Over.comp_left, Over.homMk_left]
    erw [Over.eqToHom_left, eqToHom_refl, Category.id_comp])

/-- Definition obligation of `OverPushforward.homEquiv`: evaluation of `mkSect f y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma eval_mkSect {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) {K L : SSet.{u}}
    (y : K ⟶ Y.left) (c : L ⟶ K) (a : L ⟶ A) (h : c ≫ (mkSect f y).1 = a ≫ p) :
    eval (mkSect f y) c a h =
      pullback.lift (c ≫ y) a (by simpa only [Category.assoc, mkSect] using h) ≫ f.left := by
  dsimp [eval, mkSect]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc] <;>
    repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_fst] |
      erw [pullback.lift_snd_assoc] | erw [pullback.lift_snd])
  all_goals exact congrArg (c ≫ ·) (Over.homMk_left _ _)

variable (p X)

/-- The total space of `p_* X`: its `n`-simplices are `Sect p X Δ[n]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def left : SSet.{u} where
  obj n := Sect p X (stdSimplex.obj n.unop)
  map θ := ↾(Sect.pre (SSet.stdSimplex.map θ.unop))
  map_id n := ConcreteCategory.hom_ext _ _ fun x ↦ by
    exact (congrArg (Sect.pre · x) (SSet.stdSimplex.map_id _)).trans x.pre_id
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x ↦ by
    exact (congrArg (Sect.pre · x) (SSet.stdSimplex.map_comp _ _)).trans (x.pre_comp _ _)

/-- The structure map `p_* X → B`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def hom : left p X ⟶ B where
  app n := ↾(fun x ↦ yonedaEquiv x.1)
  naturality _ _ θ := by ext x; exact (yonedaEquiv_naturality θ.unop x.1).symm

/-- `p_* X` as an object over `B`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable abbrev obj : Over B := Over.mk (hom p X)

variable {p X}

/-- The underlying map `Y → p_* X` of `toHom f`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def toLeft {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) :
    Y.left ⟶ left p X where
  app n := ↾(fun y ↦ mkSect f (yonedaEquiv.symm y))
  naturality _ _ θ := by
    ext y
    exact (congrArg (mkSect f) (yonedaEquiv_symm_naturality_left θ.unop y).symm).trans
      (pre_mkSect f _ _).symm

/-- Definition obligation of `OverPushforward.counitLeft` (its simplexwise map `counitMap`) and
`OverPushforward.homEquiv`: the map to `B` of the simplex `g` of `p_* X` is `g` followed by
the structure map.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma yonedaEquiv_fst {n : SimplexCategory} (g : stdSimplex.obj n ⟶ left p X) :
    (yonedaEquiv g).1 = g ≫ hom p X := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  rfl

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`:
restricting a simplex of `p_* X` along `c : Δ[m] → Δ[n]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma yonedaEquiv_comp_symm {m n : SimplexCategory}
    (c : stdSimplex.obj m ⟶ stdSimplex.obj n)
    (x : (left p X).obj (Opposite.op n)) :
    yonedaEquiv (c ≫ yonedaEquiv.symm x) = Sect.pre c x := by
  conv_lhs => rw [← stdSimplex_map_objEquiv c, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact congrArg (Sect.pre · x) (stdSimplex_map_objEquiv c)

/-- Definition obligation of `OverPushforward.toHom`, `OverPushforward.homEquiv` and
`SSet.pushforward`: `toLeft f` on a simplex `y` is `mkSect f y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma yonedaEquiv_comp_toLeft {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X)
    {n : SimplexCategory} (y : stdSimplex.obj n ⟶ Y.left) :
    yonedaEquiv (y ≫ toLeft f) = mkSect f y := by
  rw [yonedaEquiv_comp]
  show mkSect f (yonedaEquiv.symm (yonedaEquiv y)) = _
  rw [Equiv.symm_apply_apply]

/-- The counit on a simplex `w` of `p^* p_* X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def counitMap {n : SimplexCategory}
    (w : stdSimplex.obj n ⟶ pullback (hom p X) p) : stdSimplex.obj n ⟶ X.left :=
  eval (yonedaEquiv (w ≫ pullback.fst _ _)) (𝟙 _) (w ≫ pullback.snd _ _)
    (by rw [yonedaEquiv_fst, Category.id_comp, Category.assoc, Category.assoc, pullback.condition])

/-- The map `Y → p_* X` over `B` adjoint to `f : p^* Y → X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def toHom {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) : Y ⟶ obj p X :=
  Over.homMk (toLeft f) (hom_ext' fun n y ↦ by
    apply yonedaEquiv.injective
    rw [← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp_toLeft]
    rfl)

/-- Definition obligation of `OverPushforward.counitLeft` (`naturality`): naturality
of `counitMap`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma counitMap_comp {m n : SimplexCategory} (d : stdSimplex.obj m ⟶ stdSimplex.obj n)
    (w : stdSimplex.obj n ⟶ pullback (hom p X) p) :
    counitMap (d ≫ w) = d ≫ counitMap w := by
  have hx : yonedaEquiv ((d ≫ w) ≫ pullback.fst _ _) =
      (yonedaEquiv (w ≫ pullback.fst _ _)).pre d := by
    rw [Category.assoc, ← yonedaEquiv_comp_symm, Equiv.symm_apply_apply]
  exact (eval_congr hx rfl (Category.assoc _ _ _) _).trans ((eval_pre _ _ _ _ _).trans
    ((eval_congr rfl (by simp only [Category.id_comp, Category.comp_id]) rfl _).trans
      (comp_eval _ _ _ _ _).symm))

variable (p X)

/-- The underlying map of the counit `p^* p_* X → X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def counitLeft : pullback (hom p X) p ⟶ X.left where
  app n := ↾(fun z ↦ yonedaEquiv (counitMap (yonedaEquiv.symm z)))
  naturality m n θ := by
    ext z
    exact (congrArg (fun w ↦ yonedaEquiv (counitMap w))
      (yonedaEquiv_symm_naturality_left θ.unop z).symm).trans
        ((congrArg yonedaEquiv (counitMap_comp _ _)).trans (yonedaEquiv_naturality θ.unop _).symm)

variable {p X}

/-- Definition obligation of `OverPushforward.counit` and `OverPushforward.homEquiv`:
the counit on a simplex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma comp_counitLeft {n : SimplexCategory} (w : stdSimplex.obj n ⟶ pullback (hom p X) p) :
    w ≫ counitLeft p X = counitMap w := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  show yonedaEquiv (counitMap (yonedaEquiv.symm (yonedaEquiv w))) = _
  rw [Equiv.symm_apply_apply]

/-- Definition obligation of `SSet.pushforward` (`Adjunction.rightAdjointOfEquiv`):
naturality of `toHom` in the object over `B`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
lemma toHom_naturality {Y Y' : Over B} (k : Y' ⟶ Y) (f : (Over.pullback p).obj Y ⟶ X) :
    toHom ((Over.pullback p).map k ≫ f) = k ≫ toHom f := by
  ext : 1
  refine hom_ext' fun n y ↦ yonedaEquiv.injective ?_
  exact (yonedaEquiv_comp_toLeft _ _).trans ((mkSect_comp _ _ _).trans
    ((yonedaEquiv_comp_toLeft _ _).symm.trans (congrArg yonedaEquiv (Category.assoc _ _ _))))

variable (p X)

/-- The counit `p^* p_* X → X` over `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def counit : (Over.pullback p).obj (obj p X) ⟶ X :=
  Over.homMk (counitLeft p X) (hom_ext' fun n w ↦ by
    rw [← Category.assoc, comp_counitLeft, counitMap]
    exact eval_hom _ _ _ _)

variable {p X}

variable (p) in
/-- The bijection `(p^* Y → X) ≃ (Y → p_* X)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def homEquiv (Y : Over B) (X : Over A) :
    ((Over.pullback p).obj Y ⟶ X) ≃ (Y ⟶ obj p X) where
  toFun := toHom
  invFun g := (Over.pullback p).map g ≫ counit p X
  left_inv f := by
    ext : 1
    refine hom_ext' fun n w ↦ ?_
    rw [Over.comp_left, ← Category.assoc]
    simp only [counit, Over.homMk_left]
    rw [comp_counitLeft, counitMap]
    have hx : yonedaEquiv ((w ≫ ((Over.pullback p).map (toHom f)).left) ≫
        pullback.fst _ _) = mkSect f (w ≫ pullback.fst _ _) := by
      rw [← yonedaEquiv_comp_toLeft]
      congr 1
      erw [Category.assoc, pullback.lift_fst, Category.assoc]
      rfl
    refine (eval_congr hx rfl rfl _).trans ((eval_mkSect _ _ _ _ _).trans ?_)
    refine congrArg (· ≫ f.left) (pullback.hom_ext ?_ ?_)
    · erw [pullback.lift_fst, Category.id_comp]
    · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
  right_inv g := by
    ext : 1
    refine hom_ext' fun n y ↦ yonedaEquiv.injective ?_
    erw [yonedaEquiv_comp_toLeft]
    have hy : y ≫ g.left = yonedaEquiv.symm (yonedaEquiv (y ≫ g.left)) :=
      (Equiv.symm_apply_apply _ _).symm
    refine Sect.ext ((congrArg (y ≫ ·) (Over.w g).symm).trans
      ((Category.assoc _ _ _).symm.trans (yonedaEquiv_fst _).symm)) ?_
    ext : 1
    refine hom_ext' fun m w ↦ ?_
    simp only [mkSect, Over.comp_left, counit, Over.homMk_left]
    have e1 : w ≫ (((Over.pullback p).map (Over.homMk y rfl :
        Over.mk (y ≫ Y.hom) ⟶ Y)).left ≫ ((Over.pullback p).map g).left) ≫ counitLeft p X =
        counitMap (w ≫ ((Over.pullback p).map (Over.homMk y rfl :
          Over.mk (y ≫ Y.hom) ⟶ Y)).left ≫ ((Over.pullback p).map g).left) := by
      rw [← comp_counitLeft, Category.assoc]
    refine e1.trans (Eq.trans ?_ (Category.assoc _ _ _))
    have hx : yonedaEquiv ((w ≫ ((Over.pullback p).map (Over.homMk y rfl :
        Over.mk (y ≫ Y.hom) ⟶ Y)).left ≫ ((Over.pullback p).map g).left) ≫
          pullback.fst _ _) =
          (yonedaEquiv (y ≫ g.left)).pre (w ≫ pullback.fst _ _) := by
      rw [← yonedaEquiv_comp_symm, ← hy]
      congr 1
      exact congrArg (w ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ g.left) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _)))))
    refine (eval_congr hx rfl rfl _).trans ((eval_pre _ _ _ _ _).trans ?_)
    refine ((eval_congr rfl (Category.id_comp _) rfl _).trans ?_)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Over.eqToHom_left, eqToHom_refl,
        Category.comp_id]
      rfl
    · erw [pullback.lift_snd]
      exact (congrArg (w ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)))).trans
          ((Category.assoc _ _ _).trans (congrArg (w ≫ ·) (pullback.lift_snd _ _ _))).symm

end OverPushforward

variable {A B : SSet.{u}}

/-- `p_* : sSet/A → sSet/B`, the dependent product along `p`: the `n`-simplices of `p_* X` over
`b : Δ[n] → B` are the maps `Δ[n] ×_B A → X` over `A` (`OverPushforward.left`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def pushforward (p : A ⟶ B) : Over A ⥤ Over B :=
  Adjunction.rightAdjointOfEquiv (G_obj := OverPushforward.obj p)
    (fun Y X ↦ OverPushforward.homEquiv p Y X)
    (fun _ _ _ k f ↦ OverPushforward.toHom_naturality k f)

/-- The adjunction `p^* ⊣ p_*`, from the bijection `(p^* Y → X) ≃ (Y → p_* X)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def pullbackPushforwardAdj (p : A ⟶ B) : Over.pullback p ⊣ pushforward p :=
  Adjunction.adjunctionOfEquivRight _ _

end SSet
