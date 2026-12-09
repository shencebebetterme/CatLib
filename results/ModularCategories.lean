module

public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.Modular.Centralizer

/-! # Centralizers and ribbon fusion subcategories -/

-- In a modular fusion category, a simple class centralizes every simple
-- if and only if it is the tensor unit.
#check CatLib.ModularFusionCategory.centralizes_simples_iff

-- On a fusion subcategory supported on a closed set of simples, the inherited
-- ribbon structure is modular exactly when the corresponding S-matrix block is nonsingular.
#check CatLib.ClosedSimpleClasses.restrictRibbon_isModular_iff
