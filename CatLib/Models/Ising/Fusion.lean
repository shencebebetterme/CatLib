module

public import CatLib.TensorCategory.Basic
public import CatLib.Models.Ising.Category

/-! # Fusion structure of the Ising category -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.Ising

/-- The fusion structure with the model's specified tensor product and chosen duals. -/
instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

end CatLib.Ising
