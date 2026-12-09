module

public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.FusionCategory.MugerCentralizer
public import CatLib.Modular.MugerCriterion
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.FusionCategory.MugerLattice
public import CatLib.Modular.Centralizer

/-! # Centralizers and ribbon fusion subcategories -/

-- Objects centralizing a collection form a full braided fusion subcategory.
-- Membership is exactly the double-braiding identity against every object in the collection.
#check CatLib.centralizerBraidedFusionCategory
#check CatLib.centralizerClasses_property

-- The centralizer of a generated join is the intersection of the two centralizers.
#check CatLib.ClosedSimpleClasses.centralizer_sup

-- An object lies in the centralizer precisely when its positive and negative
-- lifts are isomorphic in the monoidal relative center of the inclusion.
#check CatLib.ClosedSimpleClasses.mem_centralizer_iff_sectionIso

-- A fusion subcategory has the sum of the squared ambient FP dimensions on its
-- simple classes. A proper inclusion strictly increases this dimension.
#check CatLib.ClosedSimpleClasses.fpDim_eq_sum
#check CatLib.ClosedSimpleClasses.strictMono_fpDim

-- Taking the whole category gives the symmetric Müger center.
#check CatLib.MugerCenter

-- Over an algebraically closed field of characteristic zero, the categorical S-matrix
-- is invertible exactly when every transparent object is a finite sum of tensor units.
#check CatLib.RibbonStructure.isModular_iff_isMugerNondegenerate_over

-- A spherical fusion category over the same field has a canonical modular center.
#check CatLib.SphericalFusionCategory.modularCenterOver

-- In a modular fusion category, a simple class centralizes every simple
-- if and only if it is the tensor unit.
#check CatLib.ModularFusionCategory.centralizes_simples_iff

-- On a fusion subcategory supported on a closed set of simples, the inherited
-- ribbon structure is modular exactly when the corresponding S-matrix block is nonsingular.
#check CatLib.ClosedSimpleClasses.restrictRibbon_isModular_iff
