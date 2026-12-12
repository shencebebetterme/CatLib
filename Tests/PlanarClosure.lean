import CatLib.TQFT.PlanarClosure
import CatLib.TensorCategory.Pivotal.Hierarchy

/-! # Evaluating loops, coupons and changes of cut on planar syntax -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT
open CatLib.TQFT.Planar

variable {ι : Type*} {Q : Word ι → Word ι → Type*} {R : Rules Q}
  {A B X Y : Word ι}

-- The relation on diagrams supports closure even in the presence of extra rules.
example {f g : Planar Q X X} (h : Related R f g) : Related R f.leftTrace g.leftTrace :=
  h.leftTrace

example {f g : Planar Q (A ⊗ X) (B ⊗ X)} (h : Related R f g) :
    Related R f.closeRight g.closeRight :=
  h.closeRight

section Pivotal
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (F : ι → C) (p : PivotalStructure C) (a : Assignment F Q)

-- A closed wire with no coupons, on an arbitrary signed word.
example (X : Word ι) :
    eval F p (Q := fun _ _ => Empty) (fun q => nomatch q) (Planar.id X).leftTrace =
      (p.dim (Word.eval F X)).asHom :=
  eval_loop F p _ X

-- The free ports have distinct labels, with the same strand closed on both ends.
example (f : Planar Q (A ⊗ X) (B ⊗ X)) :
    eval F p a f.closeRight =
      p.closeRight (A := Word.eval F A) (B := Word.eval F B) (X := Word.eval F X)
        (eval F p a f) :=
  eval_closeRight F p a f

example (f : Planar Q (X ⊗ A) (X ⊗ B)) :
    eval F p a f.closeLeft =
      p.closeLeft (A := Word.eval F A) (B := Word.eval F B) (X := Word.eval F X)
        (eval F p a f) :=
  eval_closeLeft F p a f

-- Moving the cut between coupons on the same side needs only a pivot.
example (u : Q X Y) (v : Q Y X) :
    eval F p a ((coupon u).seq (coupon v)).leftTrace =
      eval F p a ((coupon v).seq (coupon u)).leftTrace :=
  eval_cyclic F p a _ _

end Pivotal

section Spherical
variable {C : Type*} [Category* C] [SphericalCategory C]
  (F : ι → C) (a : Assignment F Q)
local notation "j" => PivotalCategory.pivotal (C := C)

-- Compute the loop from its other side using the same spherical pivot.
example (X : Word ι) :
    eval F j a (Planar.id X).rightTrace = ((j).dim (Word.eval F X)).asHom := by
  rw [← eval_changeSide F j a SphericalCategory.traceSpherical, eval_loop]

-- Recut the actual two-coupon diagram at the opposite side of the other strand.
example (u : Q X Y) (v : Q Y X) :
    eval F j a ((coupon u).seq (coupon v)).leftTrace =
      eval F j a ((coupon v).seq (coupon u)).rightTrace :=
  eval_changeCut F j a SphericalCategory.traceSpherical _ _

example (f : Planar Q (X ⊗ Y) (X ⊗ Y)) :
    eval F j a f.closeRight.leftTrace = eval F j a f.closeLeft.rightTrace :=
  eval_changeExterior F j a SphericalCategory.traceSpherical f

end Spherical

#print axioms Related.leftTrace
#print axioms Related.rightTrace
#print axioms Related.closeRight
#print axioms Related.closeLeft
#print axioms subst_leftTrace
#print axioms subst_rightTrace
#print axioms subst_closeRight
#print axioms subst_closeLeft
#print axioms eval_oppositeCup
#print axioms eval_oppositeCap
#print axioms eval_leftTrace
#print axioms eval_rightTrace
#print axioms eval_closeRight
#print axioms eval_closeLeft
#print axioms eval_loop
#print axioms eval_cyclic
#print axioms eval_changeSide
#print axioms eval_changeCut
#print axioms eval_changeExterior
