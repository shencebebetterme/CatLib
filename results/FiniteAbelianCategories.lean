/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:15:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Filtrations
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.CategoryTheory.Abelian.QuasiFrobeniusDimension
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence
public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Finite abelian categories and semisimple reconstruction

Start with the objects of a `k`-linear abelian category `C`. Simple classes
index both composition factors and the direct summands of semisimple objects.
-/

/-! ## Finiteness and projective generators -/

-- The class of a simple object remembers exactly its isomorphism type.
-- For `i : SimpleClass C`, the object `i.rep` is a chosen representative.
#check CatLib.SimpleClass
#check CatLib.SimpleClass.rep
#check CatLib.SimpleClass.of_eq_iff

-- Local finiteness combines finite-dimensional Hom spaces with finite length.
-- Finiteness adds finitely many simple classes and projective covers of simples.
#check CatLib.HasFiniteLength
#check CatLib.LocallyFinite
#check CatLib.FiniteAbelianCategory

-- Faithful exact linear functors reflect local finiteness. A linear equivalence
-- also transports finite abelianness via a projective separator.
#check CatLib.LocallyFinite.of_faithful_exact
#check CatLib.FiniteAbelianCategory.ofLinearEquivalence

-- For locally finite `C`, a projective separator characterizes finiteness.
-- The free algebra on such a separator works for a right-exact linear monad `T`.
#check CatLib.FiniteAbelianCategory.exists_projective_separator
#check CatLib.FiniteAbelianCategory.ofProjectiveSeparator
#check CatLib.MonadAlgebras.finiteAbelian

-- For linear functors from a finite abelian category to a locally finite one,
-- right exactness gives a right adjoint and left exactness gives a left adjoint.
#check CatLib.FiniteRightAdjoint.isLeftAdjoint
#check CatLib.FiniteLeftAdjoint.isRightAdjoint

/-! ## Composition factors and filtrations -/

-- A composition series determines a multiset of simple classes.
-- In a finite abelian category it is independent of the series and additive
-- on short exact sequences `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`.
#check CatLib.ObjectCompositionSeries
#check CatLib.ObjectCompositionSeries.factors
#check CatLib.ObjectCompositionSeries.factors_congr
#check CatLib.ObjectCompositionSeries.factors_shortExact

-- In a split category, the multiplicity of `i` in `X` is the dimension of
-- maps `P.obj i ⟶ X` from its projective cover.
#check CatLib.SimpleProjectiveCovers
#check CatLib.SimpleProjectiveCovers.count_factors_of_split
#check CatLib.objectGrothendieckClass_shortExact

-- The socle is unique. The `i`th coradical stage allows at most `i + 1` layers.
#check CatLib.IsSocle
#check CatLib.IsSocle.unique
#check CatLib.coradicalFiltration

/-! ## Recovering objects and functors from simples -/

-- Splitness means that the scalar map `k → End X` is bijective for every simple `X`.
-- Local finiteness over an algebraically closed field suffices.
#check CatLib.IsSplit
#check CatLib.split_of_isAlgClosed

-- A semisimple object is a finite biproduct of simples. The multiplicities
-- satisfy `dim Hom(S,X) = μ S * dim End(S)`, even over a nonsplit field.
#check CatLib.IsFiniteSemisimple
#check CatLib.IsFiniteSemisimple.exists_rep_decomposition
#check CatLib.IsFiniteSemisimple.isoSimpleBiproduct

-- Natural components on simple representatives extend to additive functors.
-- A linear functor matching the simple classes of semisimple categories
-- by isomorphisms is an equivalence when the target is split.
#check CatLib.Semisimple.extend
#check CatLib.Semisimple.extend_rep
#check CatLib.SimpleClass.isEquivalence_of_simpleEquiv

-- If there are enough projectives and each is injective, finite length forces
-- either semisimplicity or an object of infinite projective dimension.
#check CatLib.semisimple_or_infinite_projective_dimension
