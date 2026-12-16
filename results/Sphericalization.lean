module

public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign
public import CatLib.FusionCategory.Sphericalization.QuarterDescent
public import CatLib.FusionCategory.Sphericalization.QuarterFusion
public import CatLib.FusionCategory.Sphericalization.Saturation
public import CatLib.FusionCategory.Sphericalization.ArithmeticObstruction
public import CatLib.FusionCategory.Sphericalization.ComputedObstruction
public import CatLib.FusionCategory.Sphericalization.Diagonal
public import CatLib.FusionCategory.Sphericalization.RootFormula
public import CatLib.FusionCategory.Sphericalization.RootTower
public import CatLib.FusionCategory.ModularHeight

/-! # Spherical covers and obstructions to sphericality

Write `D` for the double-dual functor. Over ℂ the balanced construction
produces a spherical fusion category above a given fusion category `C`.
Whether a spherical structure descends to `C` is a separate question.
-/

/-! ## From fourth duality to the balanced cover -/

-- For `δ : 𝟭 C ≅ D ⋙ D`, a lifted object is a pair `(X, j : X ≅ D(X))`
-- with `j ≫ D(j) = δ_X`. Morphisms intertwine these lifts.
#check CatLib.NormalizedLift
#check CatLib.SphericalCover
#check CatLib.SphericalCover.forget

-- A balanced natural comparison `𝟭 C ≅ D` has tensor-compatible square.
-- This supplies the fourth-dual datum without assuming a pivotal structure.
#check CatLib.BalancedCover.exists_comparison
#check CatLib.BalancedCover.fourthDual_monoidal
#check CatLib.BalancedCover.Cover

-- The forgetful functor is monoidal and exact. The tautological pivot on
-- the cover is spherical, and `FPdim(Cover C) = 2 · FPdim(C)`.
#check CatLib.BalancedCover.forgetMonoidal
#check CatLib.BalancedCover.forgetExact
#check CatLib.BalancedCover.coverFusionCategory
#check CatLib.BalancedCover.coverPivotal_spherical
#check CatLib.BalancedCover.globalFPDim_twice

/-! ## Two lifts of each simple and signed fusion coefficients -/

-- The simple classes upstairs are `Bool × Irr(C)`. Tensoring with the
-- central sign object exchanges the two lifts, and its square is the unit.
#check CatLib.BalancedCover.simpleClasses
#check CatLib.IntrinsicSphericalization.centralSign
#check CatLib.IntrinsicSphericalization.centralSign_square

-- For lifts of two simples, the two output multiplicities satisfy
-- `N = N₊ + N₋`. Their difference `T = N₊ − N₋` is associative,
-- `|T| ≤ N` and `T ≡ N mod 2`. The balanced dimensions give a character of `T`.
#check CatLib.BalancedCover.cover_multiplicity
#check CatLib.BalancedCover.signedCoefficient_bounds
#check CatLib.BalancedCover.signedCoefficient_assoc
#check CatLib.IntrinsicSphericalization.simpleDimension_product

/-! ## Descent and finite obstruction tests -/

-- Sphericality of `C` is equivalent to choosing signs `εᵢ = ε(iᘁ)` with
-- `ε₀ = 1` and `εᵢ εⱼ εₗ T(i,j,l) = N(i,j,l)`. The numbered version tests
-- the actual signed tensor. Weak integrality suffices for descent.
#check CatLib.IntrinsicSphericalization.spherical_iff_dualCompatible_signedGauge
#check CatLib.IntrinsicSphericalization.spherical_iff_saturated_tensor

-- The order-four cover and spherical descent.
#check CatLib.QuarterCover.fusion
#check CatLib.QuarterCover.simpleEquiv
#check CatLib.QuarterCover.rank
#check CatLib.QuarterCover.pivotal
#check CatLib.QuarterCover.quarterTurnSquare
#check CatLib.QuarterCover.component_opposite
#check CatLib.QuarterCover.spherical_iff
#check CatLib.BalancedCover.spherical_of_weaklyIntegral

-- The intrinsic global dimension is a d-number. Its minimal polynomial,
-- field degree and codegree restrictions constrain possible signed tensors.
#check CatLib.IntrinsicSphericalization.intrinsicDimension_isDNumber
#check CatLib.IntrinsicSphericalization.actual_numericalConditions

-- A finite search uses only the ordinary fusion table. An empty output
-- proves sphericality. A surviving candidate still needs a realization.
#check CatLib.SignedTensorSearch.computedObstructions
#check CatLib.IntrinsicSphericalization.spherical_of_computedObstructions_empty

/-! ## Pivotal height -/

-- The sign marks the universal grading of the sphericalization. A pivot
-- amounts to a character sending this mark to minus one.
#check CatLib.BalancedCover.grading_exact
#check CatLib.BalancedCover.pivotCharacterEquiv
#check CatLib.BalancedCover.pivotalSlope_eq_character
#check CatLib.pivotalHeight
#check CatLib.pivotalHeight_eq_zero_iff
#check CatLib.pivotalHeight_eq_top_iff
#check CatLib.pivotalHeight_le_iff
#check CatLib.pivotalHeight_min_order

-- The cyclic covers give a strictly increasing tower for nonpivotal input.
-- Diagonal condensation prescribes a second factor in the marked group.
#check CatLib.RootCover.height_eq_min
#check CatLib.RootCover.tower
#check CatLib.RootCover.tower_filtration
#check CatLib.NegativeFiber.exists_equivalence
#check CatLib.BalancedCover.MarkedProduct.grading_sign
#check CatLib.BalancedCover.MarkedProduct.height

-- For a connected étale algebra in a modular category the nonzero
-- invertible rows of S times the multiplicity vector detect every slope order.
#check CatLib.ModularHeight.slopeOrders
#check CatLib.ModularHeight.two_pow_height
#check CatLib.ModularHeight.exists_even
#check CatLib.ModularHeight.even_equivalence
