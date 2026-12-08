module

public import CatLib.TensorCategory.Basic
public import CatLib.Models.EvenSU2Five.Category

/-! # Fusion structure of the even level-five SU(2) category -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.EvenSU2Five

/-- The fusion structure with the model's specified tensor product and chosen duals. -/
instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

end CatLib.EvenSU2Five
