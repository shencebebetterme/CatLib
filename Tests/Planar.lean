import CatLib.TQFT.Evaluation

/-! # A planar presentation with no imposed coupon equations -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT

universe u v
variable {ι : Type u} {Q : Word ι → Word ι → Type v} {X Y : Word ι}
  {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (F : ι → C) (p : PivotalStructure C) (a : Planar.Assignment F Q)

abbrev NoMoves (Q : Word ι → Word ι → Type v) : Planar.Rules Q := fun _ _ => False

example : RigidCategory (Presented (NoMoves Q)) := inferInstance

example (f : Planar Q X Y) :
    Presented.ofDiagram (NoMoves Q) f.mate = (Presented.ofDiagram (NoMoves Q) f)ᘁ :=
  Presented.mk_mate _ f

example (f g : Planar Q X Y) (h : Planar.Equivalent f g) :
    Presented.ofDiagram (NoMoves Q) f = Presented.ofDiagram (NoMoves Q) g :=
  (Presented.mk_eq_iff (NoMoves Q) f g).mpr h

example (f g : Planar Q X Y) (h : Planar.Equivalent f g) :
    Planar.eval F p a f.mate = Planar.eval F p a g.mate :=
  Planar.eval_eq F p a h.mate

example : (Presented.evaluate (NoMoves Q) F p a (fun h => False.elim h)).Monoidal :=
  inferInstance

example (q : Q X Y) :
    (Presented.evaluate (NoMoves Q) F p a (fun h => False.elim h)).map
      (Presented.ofDiagram (NoMoves Q) (.coupon q)) = a q := rfl

#print axioms Planar.subst_subst
#print axioms Planar.eval_interchange
#print axioms Planar.eval_mate
#print axioms Planar.eval_subst_congr
#print axioms Planar.Related.subst
#print axioms Planar.Related.sound
#print axioms Planar.eval_eq
#print axioms Presented.mk_eq_iff
#print axioms Presented.bends
#print axioms Presented.mk_mate
#print axioms Presented.evaluate
#print axioms Presented.evaluateMonoidal
#print axioms Presented.evaluate_mate
