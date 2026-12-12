import CatLib.TQFT

/-! # Public TQFT import and compatibility of its inherited structures -/

open CategoryTheory MonoidalCategory CatLib CatLib.TQFT

variable {ι : Type*} {Q : Word ι → Word ι → Type*}
    {C : Type*} [Category* C] [RibbonCategory C] (F : ι → C) (a : Planar.Assignment F Q)

example : RibbonCategory (RibbonTangle Q) := inferInstance

example : (RibbonTangle.evaluate F RibbonCategory.ribbon a).Braided := inferInstance

example (i : ι) :
    LinkDiagram.value F RibbonCategory.ribbon (LinkDiagram.unknot i 0) =
      (RibbonCategory.ribbon (C := C)).trace (𝟙 (F i)) := by
  rw [LinkDiagram.value_unknot, RibbonStructure.framedUnknot_zero]

#print axioms Ribbons.comparison_unique_on_colors
#print axioms LinkDiagram.scalar_hopf
#print axioms LinkDiagram.normalized_negative
