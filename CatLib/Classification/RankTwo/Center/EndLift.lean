/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.EndLift
public import CatLib.Classification.RankTwo.Center.CentralEnd
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.FusionCategory.Center.Trace

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped Classical

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (inductionEndEquiv_app_rep inductionEndEquiv_precomp endEvaluation inductionEndEquiv_app
   endCounit centralFamily endLift endLift_counit endLift_natural inductionComparison
   inductionComparison_counit adjunct_inductionComparison)

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Presentation

/-- In rank two, invertibility of the comparison identifies the underlying
object of induction with the explicit binary biproduct in the paper. -/
def inductionIsoOfComparison (P : Presentation k C) {I : C ⥤ Center C}
    (adj : Center.forget C ⊣ I) (V : C) [IsIso (inductionComparison k adj V)] :
    (I.obj V).1 ≅ P.kernelObj V :=
  asIso (inductionComparison k adj V) ≪≫ P.inductionEndIso k V

end Presentation

end CatLib.RankTwo
