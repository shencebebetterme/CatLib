module

public import CatLib.TensorCategory.Basic
public import CatLib.Models.GradedVec.CyclicThreeRecoupling

/-! # Fusion structure on the cyclic order-three recoupling model -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.CyclicThree

/-- The fusion structure with the model's specified tensor product and chosen duals. -/
instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

end CatLib.CyclicThree
