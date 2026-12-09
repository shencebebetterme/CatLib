module

public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.FusionCategory.MugerCentralizer
public import CatLib.Modular.MugerCriterion
public import CatLib.Modular.Centralizer

/-! # Centralizers and ribbon fusion subcategories -/

-- Objects centralizing a collection form a full braided fusion subcategory.
-- Membership is exactly the double-braiding identity against every object in the collection.
#check CatLib.centralizerBraidedFusionCategory
#check CatLib.centralizerClasses_property

-- Taking the whole category gives the symmetric Müger center.
#check CatLib.MugerCenter

-- For a complex ribbon fusion category, the categorical S-matrix is invertible
-- exactly when every transparent object is a finite sum of tensor units.
#check CatLib.RibbonStructure.isModular_iff_isMugerNondegenerate

-- The center of a complex spherical fusion category has a canonical modular structure.
#check CatLib.SphericalFusionCategory.modularCenter

-- In a modular fusion category, a simple class centralizes every simple
-- if and only if it is the tensor unit.
#check CatLib.ModularFusionCategory.centralizes_simples_iff

-- On a fusion subcategory supported on a closed set of simples, the inherited
-- ribbon structure is modular exactly when the corresponding S-matrix block is nonsingular.
#check CatLib.ClosedSimpleClasses.restrictRibbon_isModular_iff
