module

public import CatLib.TensorCategory.Basic
public import CatLib.Models.EvenE6.Category

/-! # Fusion structure of the even E₆ category -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.EvenE6

/-- The fusion structure with the model's specified tensor product and chosen duals. -/
instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

end CatLib.EvenE6
