module

public import CatLib.TensorCategory.Basic
public import CatLib.Models.Fibonacci.Category

/-! # Fusion structure of the Fibonacci category -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.Fibonacci

/-- The fusion structure with the model's specified tensor product and chosen duals. -/
instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

end CatLib.Fibonacci
