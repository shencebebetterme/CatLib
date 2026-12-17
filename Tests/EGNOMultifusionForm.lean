/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:29 +08:00
-/
import CatLib.FusionCategory.Finiteness.TensorFunctorForm

open CatLib CategoryTheory Semisimple DavydovYetter
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
    [MultifusionCategory k C] [MultifusionCategory k D]

example : ∃ K : IntermediateField ℚ k, NumberField K ∧
    ∃ (A : Type (u+1)) (_ : Category.{u} A) (_ : MultifusionCategory K A)
      (J : A ⥤ C), IsSplit K A ∧ Nonempty J.Monoidal ∧
      Nonempty (InducedCategory C J.obj ≌ C) ∧
      ∀ X Y : A, ∃ e : (k ⊗[K] (X ⟶ Y)) ≃ₗ[k] (J.obj X ⟶ J.obj Y),
        ∀ f, e (1 ⊗ₜ[K] f) = J.map f := by
  obtain ⟨K,nf,A,c,mc,J,s,_,m,h⟩ := MultifusionCategory.exists_numberField_form k C
  exact ⟨K,nf,A,c,mc,J,s,m,⟨h.equivalence⟩,h.hom⟩

example (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] :
    ∃ K : IntermediateField ℚ k, NumberField K ∧
      ∃ (A B : Type (u+1)) (_ : Category.{u} A) (_ : Category.{u} B)
        (_ : MultifusionCategory K A) (_ : MultifusionCategory K B)
        (J : A ⥤ C) (L : B ⥤ D) (G : A ⥤ B) (_ : J.Monoidal) (_ : L.Monoidal) (_ : G.Monoidal),
        IsSplit K A ∧ IsSplit K B ∧ J.Additive ∧ L.Additive ∧ IsScalarExtension K J ∧
        IsScalarExtension K L ∧ G.Additive ∧ G.Linear K ∧
        ∃ e : J ⋙ F ≅ G ⋙ L, e.hom.IsMonoidal :=
  exists_numberField_tensorFunctor_form k F

#print axioms AlgebraicFrame.spanning_over
#print axioms Framed.essSurj
#print axioms Framed.isBaseChange
#print axioms Framed.finiteBiproducts
#print axioms Framed.generators
#print axioms Framed.gradedEquivalence
#print axioms Framed.finiteAbelian
#print axioms Framed.semisimple
#print axioms AlgebraicTensorCoordinates.DefinedOver.tensorHom
#print axioms AlgebraicTensorCoordinates.DefinedOver.assoc_hom
#print axioms AlgebraicTensorCoordinates.DefinedOver.assoc_inv
#print axioms AlgebraicTensorCoordinates.DefinedOver.monoidal
#print axioms AlgebraicTensorCoordinates.DefinedOver.pairing
#print axioms AlgebraicTensorCoordinates.DefinedOver.rigid
#print axioms AlgebraicTensorCoordinates.DefinedOver.multifusion
#print axioms IsScalarExtension.equivalence
#print axioms Framed.scalarExtension
#print axioms Framed.split
#print axioms MultifusionCategory.exists_numberField_form
#print axioms TensorFunctorDefinedOver.functor
#print axioms TensorFunctorDefinedOver.comparison
#print axioms TensorFunctorDefinedOver.monoidal
#print axioms TensorFunctorDefinedOver.comparisonIso_monoidal
#print axioms exists_numberField_tensorFunctor_form
