/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:30:20 +08:00
-/
import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Separable

/-! # The two mates and the section of a multiplication counit -/

open CategoryTheory MonoidalCategory CatLib CatLib.TwoCategory CatLib.TwoCategory.TwoVect

noncomputable section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type*) [Category* C] [MultifusionCategory k C]

example (Z : Center C) : Projective Z := center_projective k Z

example (M : Type*) [Category* M] [MonoidalLeftAction C M] [MonoidalRightAction C M]
    [BimoduleCategory C C M] (F : BimoduleFunctor C C M C) (G : C ⥤ M)
    (a : F.toFunctor ⊣ G) [G.Faithful] :
    ∃ s : BimoduleFunctor.id C C C ⟶ (F.adjoint a).comp F,
      s ≫ F.adjointCounit a = 𝟙 _ :=
  adjointCounit_split k F a

example : ∃ s : BimoduleFunctor.id C C C ⟶
    ((BimoduleFunctor.id C C C).adjoint (Adjunction.id (C := C))).comp (BimoduleFunctor.id C C C),
    s ≫ (BimoduleFunctor.id C C C).adjointCounit (Adjunction.id (C := C)) = 𝟙 _ :=
  adjointCounit_split k (BimoduleFunctor.id C C C) (Adjunction.id (C := C))

#print axioms BimoduleFunctor.interchange_of_counit
#print axioms BimoduleFunctor.adjoint
#print axioms BimoduleFunctor.adjointUnit
#print axioms BimoduleFunctor.adjointCounit
#print axioms BimoduleFunctor.adjoint_left_triangle
#print axioms BimoduleFunctor.adjoint_right_triangle
#print axioms center_projective
#print axioms AlgebraObject.mulCounit_section_charZero
#print axioms adjointCounit_split
#print axioms AlgebraObject.mulBimoduleAdjoint
#print axioms AlgebraObject.separable_of_bimodule_product
