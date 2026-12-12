import CatLib.TQFT.RibbonSubstitution

/-! # Client for signed ribbon moves on three distinct blocks -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT CatLib.TQFT.RibbonDiagram
universe u v
variable {ι : Type u} {Q : Word ι → Word ι → Type v} (X Y Z : Word ι)

example : RibbonMove (Q := Q) (braid121 X Y Z) (braid212 X Y Z) :=
  .yang_baxter X Y Z

example : RibbonMove (Q := Q) ((over X Y).seq (under Y X)) (Planar.id (X ⊗ Y)) :=
  .over_under X Y

example : RibbonMove (Q := Q) ((under X Y).seq (over Y X)) (Planar.id (X ⊗ Y)) :=
  .under_over X Y

example (m : ℤ) : RibbonMove (Q := Q) (twist X m).mate (twist (Word.reverse X) m) :=
  .twist_mate X m

-- Move an unrestricted coupon and a bend across one positive crossing.
example (q : Q X Y) : RibbonMove
    (((coupon q).tensor (Planar.cup Z)).seq (over Y (Z ⊗ Word.reverse Z)))
    ((over X (𝟙_ (Word ι))).seq ((Planar.cup Z).tensor (coupon q))) :=
  .naturality _ _

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (F : ι → C) (r : RibbonStructure C) (a : Planar.Assignment F Q)

example : eval F r a (braid121 X Y Z) = eval F r a (braid212 X Y Z) :=
  RibbonMove.sound F r a (.yang_baxter X Y Z)

example (q : Q X Y) (m : ℤ) :
    eval F r a ((coupon q).seq (twist Y m)) = eval F r a ((twist X m).seq (coupon q)) :=
  RibbonMove.sound F r a (.twist_naturality _ _)

example : eval F r a (under X Y) = (β_ (Word.eval F Y) (Word.eval F X)).inv :=
  eval_under F r a X Y

example : eval F r a (twist X (-1)).mate = eval F r a (twist (Word.reverse X) (-1)) :=
  RibbonMove.sound F r a (.twist_mate X (-1))

section Substitution
variable {R : Word ι → Word ι → Type*} (σ : Substitution Q R) (b : Planar.Assignment F R)
    {d e : RibbonDiagram Q X Y}

example (h : Planar.Related RibbonMove d e) :
    Planar.Related RibbonMove (RibbonDiagram.subst σ d) (RibbonDiagram.subst σ e) :=
  subst_related σ h

example (q : Q X Y) :
    RibbonDiagram.subst σ ((coupon q).mate.seq (twist (Word.reverse X) (-2))) =
      (σ q).mate.seq (twist (Word.reverse X) (-2)) := rfl

example (q : Q X Y) :
    eval F r b (RibbonDiagram.subst σ ((coupon q).mate.seq (twist (Word.reverse X) 3))) =
      eval F r (fun p => eval F r b (σ p)) ((coupon q).mate.seq (twist (Word.reverse X) 3)) :=
  eval_subst σ F r b _

end Substitution

#print axioms Planar.Related.map_subst
#print axioms RibbonDiagram.subst_id
#print axioms RibbonDiagram.subst_subst
#print axioms RibbonDiagram.eval_subst
#print axioms RibbonMove.subst
#print axioms RibbonDiagram.subst_related
#print axioms RibbonDiagram.related_subst
#print axioms RibbonDiagram.assignment
#print axioms RibbonDiagram.eval
#print axioms RibbonDiagram.eval_twist_mate
#print axioms RibbonMove.sound
