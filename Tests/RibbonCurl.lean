import CatLib.TQFT.RibbonCurl

/-! # Client for the two framed curls on a composite boundary -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT CatLib.TQFT.RibbonDiagram
variable {ι : Type*} {Q : Word ι → Word ι → Type*} (X Y : Word ι)
    {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (F : ι → C) (r : RibbonStructure C) (a : Planar.Assignment F Q)

example : eval F r a (capPos (X ⊗ Y)) = eval F r a (capNeg (X ⊗ Y)) :=
  (eval_capPos F r a _).trans (eval_capNeg F r a _).symm

example : eval F r a (over X X).closeRight = r.θ.hom.app (Word.eval F X) := by
  rw [← show curlPos (Q := Q) X = (over X X).closeRight from rfl, eval_curlPos,
    eval_twist, r.framing_one]

example : eval F r a (under X X).closeRight = r.θ.inv.app (Word.eval F X) := by
  rw [← show curlNeg (Q := Q) X = (under X X).closeRight from rfl, eval_curlNeg,
    eval_twist, r.framing_neg, r.framing_one]
  rfl

example : eval F r a (curlPos X) ≫ eval F r a (curlNeg X) = 𝟙 _ := by
  rw [eval_curlPos, eval_curlNeg, eval_twist, eval_twist, r.framing_neg]
  exact (r.framing 1).hom_inv_id_app _

#print axioms CatLib.closeRightWith_braiding
#print axioms CatLib.closeRightWith_braiding_inv
#print axioms CatLib.BraidingTwist.closeRight_braiding
#print axioms CatLib.RibbonStructure.signed_caps
#print axioms CatLib.RibbonStructure.closeRight_braiding_inv
#print axioms CatLib.TQFT.Word.cap_reverse
#print axioms CatLib.TQFT.Word.cap_reverse_neg
#print axioms CatLib.TQFT.RibbonDiagram.eval_capPos
#print axioms CatLib.TQFT.RibbonDiagram.eval_capNeg
#print axioms CatLib.TQFT.RibbonDiagram.eval_curlPos
#print axioms CatLib.TQFT.RibbonDiagram.eval_curlNeg
