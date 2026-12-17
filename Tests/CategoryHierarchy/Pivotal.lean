/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:43:30 +08:00
-/
import CatLib.TensorCategory.Ribbon.Hierarchy

/-! Different local pivots on the same fusion category, and the pivot selected by a ribbon. -/

open CategoryTheory CatLib

noncomputable section

variable (k : Type*) [Field k] (C : Type*) [Category* C]

section
variable [FusionCategory k C] (p q : PivotalStructure C)

-- Both choices use the same original tensor product and duals.
example : (PivotalFusionCategory.ofPivotal k p).toFusionCategory =
    (PivotalFusionCategory.ofPivotal k q).toFusionCategory := rfl

-- Installing the second pivot locally recovers its own comparison with the double dual.
example (distinct : p ≠ q) :
    (letI := PivotalFusionCategory.ofPivotal k p; PivotalCategory.pivotal (C := C)) ≠
    (letI := PivotalFusionCategory.ofPivotal k q; PivotalCategory.pivotal (C := C)) := distinct

end

section
variable [M : ModularTensorCategory k C]

example : SphericalFusionCategory k C := inferInstance
example : BalancedCategory C := inferInstance
example (X : C) (f : X ⟶ X) :
    SphericalCategory.trace f = (M.ribbon.trace f).asHom := rfl

end
