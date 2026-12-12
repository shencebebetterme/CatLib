import CatLib.TQFT.TorusConvention

/-! # The two projective torus generators measured by closed diagrams -/

noncomputable section
open CategoryTheory CatLib CatLib.TQFT.LinkDiagram CatLib.FusionCenter
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (i j : SimpleClass C)
local notation "colors" => (fun a : SimpleClass C => SimpleClass.rep a)

example :
    (ribbonHopfGL r hm).val i j = scalar ℂ colors r (hopf (.of (.up i)) (.of (.up j))) :=
  projectiveS_entry r hm i j

example : (ribbonTranslationGL r).val i i * scalar ℂ colors r (unknot i 0) =
    scalar ℂ colors r (unknot i (-1)) := by
  rw [projectiveT_entry, scalar_loop, div_mul_cancel₀ _ (ribbonDimension_ne_zero r i)]

#print axioms projectiveS_entry
#print axioms projectiveT_entry
#print axioms centerS_entry
