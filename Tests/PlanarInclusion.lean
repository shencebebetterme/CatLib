import CatLib.TQFT.PlanarInclusion
import CatLib.TQFT.BendMoves

/-! # Restricting ribbon diagrams to the planar calculus -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT CatLib.TQFT.Planar

variable {ι : Type*} {Q : Word ι → Word ι → Type*} {X Y : Word ι}
    (S : Rules (RibbonGenerator Q))

-- No extra relations are needed to interpret basic planar diagrams in any ribbon quotient.
example : (Ribbons.fromPlanar S).Monoidal := inferInstance

-- Test inclusion with nonempty relations, including mate reversal for tensor products.
private theorem includesBends : Ribbons.IncludesPlanar (Q := Q) BendMove BendMove :=
  fun e => .extra (.inr (e.subst (fun q => RibbonDiagram.coupon q)))

private abbrev includeBends : Presented (Q := Q) BendMove ⥤ Ribbons (Q := Q) BendMove :=
  Ribbons.planarInclusion BendMove BendMove includesBends

example : (includeBends (Q := Q)).Monoidal := inferInstance

example (A : Presented (Q := Q) BendMove) :
    includeBends.map (η_ A (Aᘁ)) = η_ (includeBends.obj A) ((includeBends.obj A)ᘁ) :=
  Presented.substitute_cup _ _ _ includesBends A

example {A B : Presented (Q := Q) BendMove} (f : A ⟶ B) :
    includeBends.map (fᘁ) = (includeBends.map f)ᘁ :=
  Presented.substitute_mate _ _ _ includesBends f

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (F : ι → C) (r : RibbonStructure C) (a : Assignment F Q)
    (hs : ∀ {A B} {f g : RibbonDiagram Q A B}, S f g →
      RibbonDiagram.eval F r a f = RibbonDiagram.eval F r a g)

example (q : Q X Y) :
    (Ribbons.evaluate S F r a hs).map (Ribbons.classOf S (coupon q).mate.toRibbon) =
      Word.mate F r.toBraidingTwist.toPivotal (X := X) (Y := Y) (a q) :=
  (Ribbons.evaluate_toRibbon S F r a hs _).trans (eval_mate F _ a _)

-- The right side uses the original planar proof of the bend equations.
example :
    includeBends ⋙ Ribbons.evaluate BendMove F r a
      (BendMove.sound F r.toBraidingTwist.toPivotal (RibbonDiagram.assignment F r a)) =
    Presented.evaluate BendMove F r.toBraidingTwist.toPivotal a
      (BendMove.sound F r.toBraidingTwist.toPivotal a) :=
  Ribbons.planarInclusion_evaluate BendMove BendMove F r a _ includesBends

#print axioms CatLib.TQFT.Presented.substituteMonoidal
#print axioms CatLib.TQFT.Presented.substitute_mate
#print axioms CatLib.TQFT.Presented.substitute_evaluate
#print axioms CatLib.TQFT.Ribbons.planarInclusionMonoidal
#print axioms CatLib.TQFT.Ribbons.fromPlanar_evaluate
#print axioms CatLib.TQFT.Ribbons.eval_toRibbon
#print axioms CatLib.TQFT.Ribbons.evaluate_toRibbon
#print axioms CatLib.TQFT.Ribbons.planarInclusion_evaluate
