module

public import CatLib.FusionCategory.FusionTensorPowers
public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.SubcategoryProduct
public import CatLib.FusionCategory.MugerLattice
public import CatLib.FusionCategory.Dimension.Join

/-! # Fusion subcategories, their lattice and gradings

For a fusion category over an algebraically closed field, a set of simple
classes can determine a full subcategory. The lattice formulas below use
the braiding. The grading construction works without one.
-/

/-! ## From simple classes to a fusion category -/

-- A closed set contains the unit and is stable under duals and all
-- simple summands of products. The corresponding objects have support in that set.
#check CatLib.ClosedSimpleClasses
#check CatLib.ClosedSimpleClasses.property
#check CatLib.ClosedSimpleClasses.Category

-- The inclusion is exact. The simple classes of the resulting fusion category
-- are the selected classes of `C`, with the original tensor multiplicities.
#check CatLib.ClosedSimpleClasses.fusionCategory
#check CatLib.ClosedSimpleClasses.exactInclusion
#check CatLib.ClosedSimpleClasses.simpleEquiv
#check CatLib.ClosedSimpleClasses.multiplicity

-- The unit occurs in a positive tensor power of any simple. A nonzero
-- collection closed under finite sums, subquotients and products therefore
-- already defines a tensor subcategory.
#check CatLib.exists_tensorPower_from_unit
#check CatLib.isTensorSubcategory_of_subquotients_tensor

/-! ## Products and centralizers in a braided fusion category -/

-- A simple belongs to `S ⊔ T` exactly when it is a retract of `A ⊗ B`
-- with `A` in `S` and `B` in `T`. If the only common simple is the unit,
-- the product of two such simples is simple.
#check CatLib.ClosedSimpleClasses.mem_sup_iff_product
#check CatLib.ClosedSimpleClasses.simple_tensorProduct

-- For `S ≤ H`, the modular law reads `H ⊓ (S ⊔ T) = S ⊔ (H ⊓ T)`.
-- Dimensions satisfy `d S * d T = d (S ⊔ T) * d (S ⊓ T)`.
#check CatLib.ClosedSimpleClasses.inf_sup_of_le
#check CatLib.ClosedSimpleClasses.fpDim_mul_eq_sup_mul_inf

-- Centralization is symmetric, reverses inclusions and sends joins to meets.
-- Applying it three times agrees with applying it once.
#check CatLib.ClosedSimpleClasses.le_centralizer_iff
#check CatLib.ClosedSimpleClasses.centralizer_antitone
#check CatLib.ClosedSimpleClasses.centralizer_sup
#check CatLib.ClosedSimpleClasses.centralizer_triple

/-! ## Homogeneous components -/

-- A grading assigns degrees with `deg Z = deg X * deg Y` whenever the
-- simple `Z` occurs in `X ⊗ Y`. Every universal degree occurs.
#check CatLib.FusionGrading
#check CatLib.fusionUniversalGradingGroup
#check CatLib.fusionUniversalGrading
#check CatLib.fusionUniversalGrading_faithful

-- The full component of degree `g` has precisely the simples of degree `g`.
-- Its inclusion is exact, and the component of degree `1` is a fusion category.
#check CatLib.FusionGrading.Component
#check CatLib.FusionGrading.componentSimpleEquiv
#check CatLib.FusionGrading.componentExact
#check CatLib.FusionGrading.neutralFusionCategory
