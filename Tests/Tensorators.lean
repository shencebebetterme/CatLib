import CatLib.FusionCategory.Finiteness.Tensorators

/-! # The space of tensorators on an additive functor -/

open CategoryTheory CatLib CatLib.DavydovYetter

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]
    [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
    [Linear k D] [MonoidalLinear k D] [∀ X Y : D, Module.Finite k (X ⟶ Y)]
    (F : C ⥤ D) [F.Additive] [F.Linear k]

example : Finite (Quotient (TensoratorSpace.gaugeSetoid F)) :=
  finite_tensorator_classes k F

#print axioms CatLib.Affine.finite_quadratic_quotient
#print axioms CatLib.Affine.finite_unit_orbits
#print axioms CatLib.Semisimple.finite_natural_maps
#print axioms CatLib.DavydovYetter.associativityForm_derivative
#print axioms CatLib.DavydovYetter.TensoratorSpace.regular_changeBasis
#print axioms CatLib.DavydovYetter.finite_tensorator_classes
