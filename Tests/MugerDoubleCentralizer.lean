import CatLib.FusionCategory.MugerDoubleCentralizer

noncomputable section
open CategoryTheory MonoidalCategory CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

example : S.centralizer.centralizer = S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer :=
  S.doubleCentralizer

example (h : IsMugerNondegenerate C) : S.centralizer.centralizer = S :=
  S.doubleCentralizer_of_ambient_nondegenerate h

example (U X : C) (h : S.property U) :
    (simpleSupportProjector k S.mem).app (U ⊗ X) = U ◁ (simpleSupportProjector k S.mem).app X :=
  S.supportProjector_tensor_left h X

#print axioms CatLib.FusionCenter.support_intertwines_iff
#print axioms CatLib.ClosedSimpleClasses.inf_sup_of_le
#print axioms CatLib.ClosedSimpleClasses.doubleCentralizer_of_ambient_nondegenerate
#print axioms CatLib.ClosedSimpleClasses.doubleCentralizer
