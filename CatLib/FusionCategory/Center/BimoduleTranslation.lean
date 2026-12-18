/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:03:48 +08:00
-/
module

public import CatLib.FusionCategory.BimoduleMorita
public import CatLib.FusionCategory.Center.MoritaOverlap

/-! # Central translations as bimodules under the Morita equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (A : Mon C)

/-- The free right module on Z with the left action crossing A through Z. -/
abbrev translation (Z : Center C) : Bimod A A :=
  (ModuleFunctor.centralTranslation (M := RightModules A.X) Z).representingBimodule

variable [Nonempty (SimpleClass (RightModules A.X))]
    (sep : IsSeparableAlgebraObject A.X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))

def translationIso (Z : Center C) :
    letI := bimoduleFusion k A sep irr
    ((bimoduleCenterEquivalence k A sep irr).equiv.inverse.obj Z).1 ≅ translation k A Z := by
  letI := bimoduleFusion k A sep irr
  let e := bimoduleMoritaDual k A sep irr
  let ex := RightModules.exactAction_of_separable k A.X sep
  let i := e.underlyingTranslation ex Z
  let j := (unmopEquiv _).functor.mapIso i
  let b := tensorByBimodule.bimoduleEquivalence k A A
  let X := ((bimoduleCenterEquivalence k A sep irr).equiv.inverse.obj Z).1
  exact b.unitIso.app X ≪≫ b.inverse.mapIso j

end CatLib.FusionCenter
