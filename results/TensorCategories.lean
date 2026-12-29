/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:15:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FreeRigid.IsotopyClasses

public import CatLib.TensorCategory.Distinguished.QuadrupleDual
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import CatLib.CategoryTheory.Monoidal.UnitUniqueness
public import CatLib.FusionCategory.ObjectPresentation
public import CatLib.FusionCategory.Pointed.Basic
public import CatLib.TensorCategory.Resize
public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.FiniteTensor
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.TensorCategory.Equivariantization
public import CatLib.TensorCategory.FiberFunctor
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # From monoidal categories to fusion categories

The classes below share the underlying category `C`. Use `FusionCategory k C`
to obtain the structures together, or `IsFusionCategory k C` to state the
laws for structures already in scope.
-/

/-! ## The category hierarchy -/

-- Multitensor categories are locally finite, abelian, linear and rigid,
-- with bilinear tensor product. A tensor category also has scalar unit endomorphisms.
#check CatLib.MultitensorCategory
#check CatLib.TensorCategory
#check CatLib.TensorCategory.unitEndEquiv

-- Finiteness concerns projective covers and simple classes.
-- Multifusion adds semisimplicity. Fusion also requires `k ≃ₐ[k] End (𝟙_ C)`.
#check CatLib.FiniteMultitensorCategory
#check CatLib.FiniteTensorCategory
#check CatLib.MultifusionCategory
#check CatLib.FusionCategory
#check CatLib.FusionCategory.simpleUnit

-- These constructors keep the existing abelian, tensor and duality data.
#check CatLib.IsFusionCategory
#check CatLib.FusionCategory.ofExisting
#check CatLib.FusionCategory.ofSemisimple

/-! ## Transport along tensor equivalences

Use the law-level constructors with an existing abelian and rigid structure.
If only the duals have been chosen, the equivalence supplies the abelian structure.
With no choice of duals it supplies those as well.
-/
#check CatLib.unit_scalars_of_faithful
#check CatLib.unit_scalars_of_equivalence
#check CatLib.IsMultifusionCategory.ofMonoidalEquivalence
#check CatLib.IsFusionCategory.ofMonoidalEquivalence
#check CatLib.FusionCategory.ofEquivalenceWithRigid
#check CatLib.FusionCategory.ofMonoidalEquivalence
#check CatLib.FiniteTensorCategory.ofMonoidalEquivalence
#check CatLib.FiniteTensorCategory.model

-- Objects with extra labels can retain the labels under tensor products
-- and duals. Evaluation is a strict tensor equivalence preserving traces.
#check CatLib.ObjectPresentation
#check CatLib.ObjectPresentation.equivalence
#check CatLib.ObjectPresentation.eval_tensor
#check CatLib.ObjectPresentation.trace

/-! ## Coherence, exactness and duality -/

-- Evaluation gives a monoidal equivalence from the strict category of words.
-- Two cancellable units admit a unique multiplication-compatible isomorphism.
#check CatLib.Strictification.strictMonoidalEquivalence
#check CatLib.existsUnique_unitIso

-- Tensoring on either side preserves short exact sequences.
-- Images satisfy `image (f ⊗ₘ g) ≅ image f ⊗ image g`.
#check CatLib.tensorLeft_shortExact
#check CatLib.tensorRight_shortExact
#check CatLib.imageTensorIso

-- With simple unit, a dual pair with nonzero first object has monic
-- coevaluation and epic evaluation. Projectivity of the unit detects semisimplicity.
#check CatLib.coevaluation_mono_evaluation_epi
#check CatLib.projective_unit_iff_semisimple

-- Projectives are stable under tensoring and duality, and are injective.
#check CatLib.projective_tensor_left
#check CatLib.projective_dual
#check CatLib.injective_of_projective

-- The dual of the projective cover of `𝟙_ C` covers the distinguished simple.
-- In a fusion category the unit itself is distinguished.
#check CatLib.IsDistinguishedObject
#check CatLib.IsUnimodularCategory
#check CatLib.FusionCategory.isUnimodular

/-! ## Invertible objects and pointed categories -/

-- Tensor invertibility means that the isomorphism class is a unit in the
-- monoid of objects of the skeleton. With simple unit, such objects are simple.
#check CatLib.IsTensorInvertible
#check CatLib.isTensorInvertible_iff_isUnit
#check CatLib.IsTensorInvertible.simple

-- In a pointed category every simple is invertible. With simple unit this
-- gives `SimpleClass C ≃ (Skeleton C)ˣ`.
#check CatLib.IsPointedTensorCategory
#check CatLib.PointedFusionCategory
#check CatLib.simpleClassEquivTensorUnits

/-! ## Functors, tensor subcategories and group actions -/

-- A tensor functor is faithful, linear, exact and strong monoidal.
-- A fiber functor takes values in finite-dimensional vector spaces.
#check CatLib.IsTensorFunctor
#check CatLib.IsFiberFunctor

-- The adjoint subcategory is generated by `X ⊗ Xᘁ` for simple `X`.
-- Iterating this construction gives the upper central series.
#check CatLib.IsTensorSubcategory
#check CatLib.adjointSubcategory
#check CatLib.tensorUpperCentral
#check CatLib.IsNilpotentFusion

-- An equivariant object has coherent isomorphisms `T g X ≅ X`.
-- For a braided action, the ambient braiding lifts to equivariant objects.
#check CatLib.CategoricalGroupAction
#check CatLib.MonoidalGroupAction
#check CatLib.IsBraidedGroupAction
#check CatLib.EquivariantObject
#check CatLib.EquivariantObject.forget
#check CatLib.EquivariantObject.braidingIso

/-! ## Radford's formula for tensor categories -/

#check CatLib.Radford.socleCrossing
#check CatLib.Radford.quadrupleDual_conjugation
#check CatLib.Radford.doubleLeftDual_conjugation

-- Planar diagrams of the free rigid category
#check CatLib.Autonomous.Diagram.isotopyEquivHom
#check CatLib.Autonomous.Diagram.read_tensor
