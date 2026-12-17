/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:17:53 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Norm
public import CatLib.CategoryTheory.Dagger.OrthogonalSplitting
public import CatLib.TensorCategory.Unitary.Modular
public import CatLib.TensorCategory.Unitary.SimpleStandardSolution
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.FusionCategory.Dimension.PseudoUnitary

/-! # Dagger categories, unitary fusion categories and positive dimensions

Use the chosen dagger to test a morphism for unitarity. The separate
pseudo-unitarity condition compares two dimensions of a complex fusion category.
-/

/-! ## Adjoints and norms -/

-- The dagger reverses composition and satisfies `dagger (dagger f) = f`.
-- For an isomorphism `e`, unitarity means `dagger e.hom = e.inv`.
#check CatLib.DaggerCategory
#check CatLib.dagger
#check CatLib.IsUnitaryIso

-- The C*-identity gives `norm (dagger f ≫ f) = norm f ^ 2`.
-- Taking adjoints or composing with a unitary preserves the norm.
#check CatLib.CStarCategory
#check CatLib.CStarCategory.norm_dagger_comp
#check CatLib.CStarCategory.norm_dagger
#check CatLib.CStarCategory.norm_comp_unitary

-- In an idempotent-complete category with finite-dimensional endomorphisms,
-- a self-adjoint projection splits as `dagger j ≫ j` with `j ≫ dagger j = 𝟙 _`.
#check CatLib.CStarCategory.exists_orthogonal_splitting

/-! ## Standard solutions of the duality equations -/

-- The dagger preserves tensor products, and the associator and unitors
-- are unitary. A unitary fusion category uses the same complex-linear Hom spaces.
#check CatLib.UnitaryMonoidalCategory
#check CatLib.UnitaryFusionCategory
#check CatLib.UFC
#check CatLib.UnitaryFusionCategory.ofExisting

-- Taking daggers exchanges evaluation and coevaluation. A solution is standard
-- when the two closures of each `f : X ⟶ X` agree.
#check CatLib.DualitySolution.adjoint
#check CatLib.DualitySolution.cupClosure
#check CatLib.DualitySolution.capClosure
#check CatLib.DualitySolution.IsStandard

-- For a simple object, a positive rescaling of the pairing gives a standard one.
#check CatLib.DualitySolution.exists_positive_standard_rescaling
#check CatLib.DualitySolution.exists_standard

/-! ## Ribbon compatibility and positivity -/

-- A unitary ribbon structure requires unitary braiding and twist, positive
-- simple dimensions and agreement with the trace of standard solutions.
#check CatLib.RibbonStructure.HasStandardSolutions
#check CatLib.IsUnitaryRibbon
#check CatLib.UnitaryBraidedFusionCategory
#check CatLib.UnitaryRibbonFusionCategory
#check CatLib.UnitaryModularTensorCategory
#check CatLib.UMTC
#check CatLib.UnitaryModularTensorCategory.ofExisting

-- The categorical dimension sums squared norms over simple classes.
-- Pseudo-unitarity identifies this sum with the global FP dimension.
#check CatLib.squaredNormOfIso
#check CatLib.categoricalDimOfIso
#check CatLib.IsPseudoUnitary
#check CatLib.PseudoUnitaryFusionCategory

-- A pivot positive on simples computes their FP dimensions.
-- If it is also spherical, the category is pseudo-unitary.
#check CatLib.PivotalStructure.dimension_eq_fpDim_of_positive
#check CatLib.PivotalStructure.isPseudoUnitary_of_positive
