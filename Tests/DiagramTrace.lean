import CatLib.TensorCategory.Pivotal.DiagramTraceCut
import CatLib.TensorCategory.Pivotal.Hierarchy

/-! # Closing open diagrams and changing the exterior region without braidings -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
open scoped MonoidalCategory

section Pivotal

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C) {A B X Y : C}

-- Change the type of the feedback strand while keeping both open ends fixed.
example (g : X ⟶ Y) (f : A ⊗ Y ⟶ B ⊗ X) :
    p.closeRight (f ≫ B ◁ g) = p.closeRight (A ◁ g ≫ f) :=
  p.closeRight_dinatural g f

example (g : X ⟶ Y) (f : Y ⊗ A ⟶ X ⊗ B) :
    p.closeLeft (f ≫ g ▷ B) = p.closeLeft (g ▷ A ≫ f) :=
  p.closeLeft_dinatural g f

-- Close a tensor block, leaving distinct input and output labels.
example (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    p.closeRight f =
      p.closeRight (p.closeRight ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)) :=
  p.closeRight_tensor f

example (f : (X ⊗ Y) ⊗ A ⟶ (X ⊗ Y) ⊗ B) :
    p.closeLeft f =
      p.closeLeft (p.closeLeft ((α_ X Y A).inv ≫ f ≫ (α_ X Y B).hom)) :=
  p.closeLeft_tensor f

-- No assumption identifies a unit endomorphism with a field element.
example (f : A ⟶ B) :
    p.closeRight (f ⊗ₘ 𝟙 X) = f ≫ (ρ_ B).inv ≫ B ◁ (p.dim X).asHom ≫ (ρ_ B).hom := by
  rw [p.closeRight_tensorHom, p.leftTrace_id]

end Pivotal

section Spherical

variable {C : Type*} [Category* C] [SphericalCategory C] {X Y : C}
local notation "p" => PivotalCategory.pivotal (C := C)

-- The two cuts of a contractible loop give the same dimension.
example (X : C) :
    (p).closeLeft ((ρ_ X).hom ≫ 𝟙 X ≫ (ρ_ X).inv) = ((p).dim X).asHom := by
  rw [(p).closeLeft_eq_rightTrace, ← SphericalCategory.traceSpherical, (p).leftTrace_id]

-- Move the cut past one coupon and change the side of the closure.
example (f : X ⟶ Y) (g : Y ⟶ X) :
    (p).closeRight ((λ_ X).hom ≫ (f ≫ g) ≫ (λ_ X).inv) =
      (p).closeLeft ((ρ_ Y).hom ≫ (g ≫ f) ≫ (ρ_ Y).inv) := by
  rw [(p).closeRight_eq_leftTrace, (p).closeLeft_eq_rightTrace]
  exact (SphericalCategory.traceSpherical (C := C)).changeCut f g

example (f : X ⊗ Y ⟶ X ⊗ Y) :
    (p).leftTrace ((p).closeRight f) = (p).rightTrace ((p).closeLeft f) :=
  (SphericalCategory.traceSpherical (C := C)).changeExterior f

-- Undo the first partial closure, move the exterior, and close the other block.
example (f : X ⊗ Y ⟶ X ⊗ Y) :
    TraceCut.eval p (.left ((p).closeRight f)) =
      TraceCut.eval p (.right ((p).closeLeft f)) := by
  apply TraceCut.eval_eq (SphericalCategory.traceSpherical (C := C))
  exact .trans _ _ _ (.symm _ _ (.rel _ _ (.closeRight f)))
    (.trans _ _ _ (.rel _ _ (.exterior f)) (.rel _ _ (.closeLeft f)))

end Spherical

#print axioms closeRightWith_slide
#print axioms closeLeftWith_slide
#print axioms PivotalStructure.closeRight_natural
#print axioms PivotalStructure.closeLeft_natural
#print axioms PivotalStructure.closeRight_dinatural
#print axioms PivotalStructure.closeLeft_dinatural
#print axioms PivotalStructure.close_interchange
#print axioms PivotalStructure.closeRight_tensor
#print axioms PivotalStructure.closeLeft_tensor
#print axioms PivotalStructure.closeRight_unit
#print axioms PivotalStructure.closeLeft_unit
#print axioms PivotalStructure.closeRight_eq_leftTrace
#print axioms PivotalStructure.closeLeft_eq_rightTrace
#print axioms PivotalStructure.closeRight_whiskerLeft
#print axioms PivotalStructure.closeLeft_whiskerRight
#print axioms PivotalStructure.closeRight_tensorHom
#print axioms PivotalStructure.closeLeft_tensorHom
#print axioms PivotalStructure.leftTrace_closeRight
#print axioms PivotalStructure.rightTrace_closeLeft
#print axioms PivotalStructure.IsTraceSpherical.changeCut
#print axioms PivotalStructure.IsTraceSpherical.changeExterior

#print axioms TraceCut.eval_eq
#print axioms TraceCut.invariant_iff
#print axioms TraceCut.evaluate
#print axioms TraceCut.evaluate_mk
