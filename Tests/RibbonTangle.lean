import CatLib.TQFT.RibbonTangle
import CatLib.TQFT.RibbonComparison

/-! # A typed ribbon signature with unrestricted colors and coupons -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT RibbonDiagram RibbonTangle

variable {ι : Type*} {Q : Word ι → Word ι → Type*} {X Y : Word ι}
  {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  (F : ι → C) (r : RibbonStructure C) (a : Planar.Assignment F Q)

example : RibbonCategory (RibbonTangle Q) := inferInstance

example : (evaluate F r a).Braided := inferInstance

example (q : Q X Y) : (evaluate F r a).map (ofDiagram (coupon q)) = a q :=
  evaluate_coupon F r a q

example (X Y Z : Word ι) :
    ofDiagram (Q := Q) (braid121 X Y Z) = ofDiagram (braid212 X Y Z) :=
  braid X Y Z

example (X : Word ι) :
    ofDiagram (curlPos X) ≫ ofDiagram (curlNeg X) = 𝟙 (⟨X⟩ : RibbonTangle Q) :=
  curl_cancel X

example (X : Word ι) :
    (evaluate F r a).map (ofDiagram (curlNeg X)) = r.θ.inv.app (Word.eval F X) := by
  rw [curl_negative, evaluate_diagram, eval_twist, r.framing_neg, r.framing_one]
  rfl

example (X : RibbonTangle Q) :
    (evaluate F r a).map ((Ribbons.ribbon FramedMove).θ.hom.app X) =
      r.θ.hom.app ((evaluate F r a).obj X) := evaluate_twist F r a X

#print axioms Presented.BoundaryComparison.existsUnique
#print axioms Ribbons.ribbon
#print axioms Ribbons.ribbonCategory
#print axioms Ribbons.evaluateBraided
#print axioms Ribbons.evaluate_turns
#print axioms Ribbons.evaluate_twist
#print axioms Ribbons.comparison_unique
#print axioms Ribbons.comparison_unique_on_colors
#print axioms FramedMove.sound
#print axioms RibbonTangle.subst_eq
#print axioms RibbonTangle.braid
#print axioms RibbonTangle.curl_cancel
#print axioms RibbonTangle.evaluate
#print axioms RibbonTangle.evaluateBraided
#print axioms RibbonTangle.evaluate_coupon
#print axioms RibbonTangle.evaluate_twist
