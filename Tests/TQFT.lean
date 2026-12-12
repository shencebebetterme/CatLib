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


/-! The same import exposes the algebraic and finite gauge trace theorems. -/
noncomputable section Blocks
open ModularFunctor
variable (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B]
    [FusionCategory k B] [Fintype (SimpleClass B)]

example (g : ℕ) (L : List B) : Module.Finite k (block k B g L) := block_finite k B g L
example : block k B 1 [] ≃ₗ[k] (SimpleClass B → k) := torusCoordinates k B
example (p : IsPointedTensorCategory (C := B)) (g : ℕ) :
    Module.finrank k (block k B g []) = Fintype.card (SimpleClass B) ^ g :=
  pointed_closed_finrank k p g

end Blocks

#print axioms ModularFunctor.marked_verlinde
#print axioms ModularFunctor.FusionTree.surfaceEquiv
#print axioms LinkDiagram.centerLens_periodic_iff
#print axioms FiniteGauge.invariant_threeSphere
#print axioms FiniteGauge.trace_identity
