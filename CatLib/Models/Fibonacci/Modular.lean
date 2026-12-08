module

public import CatLib.Models.Fibonacci
public import CatLib.Models.Fibonacci.Fusion
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # The modular fusion structure on the Fibonacci category -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace CatLib.Fibonacci

/-- The original fusion and braiding, with the ribbon used in `sMatrix_eq`. -/
instance modularFusionCategory : ModularFusionCategory ℂ Category := by
  letI : BraidedFusionCategory ℂ Category := .ofExisting ℂ Category
  letI : PremodularCategory ℂ Category := .ofRibbon ℂ ribbon
  exact .ofModular ℂ modular

end CatLib.Fibonacci
