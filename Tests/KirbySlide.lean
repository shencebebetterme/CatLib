import CatLib.TQFT.KirbySlide

/-! # Slide along a Kirby cable that passes through a framed meridian -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT CatLib.FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [BraidedCategory C]
    (r : RibbonStructure C) (U V : C) (m : ℤ)
local notation "Ω" => LinkDiagram.kirbyColor k r
local notation "P" => r.toBraidingTwist.toPivotal

example : weightedCable k P (r.framedMeridian V m) Ω U =
    U ◁ weightedClosure k P (r.framedMeridian V m) Ω :=
  kirby_slide k (r.framedMeridian V m) r U

example :
    ∑ i : SimpleClass C, Ω i • ribbonTrace k r (U ⊗ V)
      ((P).closeLeft (X := i.rep) (A := U ⊗ V) (B := U ⊗ V)
        ((α_ i.rep U V).inv ≫ (r.framedMeridian V m).app (i.rep ⊗ U) ≫ (α_ i.rep U V).hom)) =
    ∑ i : SimpleClass C, Ω i • ribbonTrace k r (U ⊗ V)
      (U ◁ (P).closeLeft (X := i.rep) (A := V) (B := V) ((r.framedMeridian V m).app i.rep)) :=
  kirby_slide_context k (r.framedMeridian V m) r U (ribbonTrace k r (U ⊗ V))

#print axioms pivotal_slide
#print axioms kirby_slide
#print axioms kirby_slide_reverse
#print axioms kirby_slide_context
