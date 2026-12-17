/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:43:07 +08:00
-/
import CatLib.FusionCategory.Finiteness.NumberFieldTensorFunctor

open CategoryTheory CatLib CatLib.DavydovYetter CatLib.Semisimple
open MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
    [MultifusionCategory k C] [MultifusionCategory k D]

example : ∃ K : IntermediateField ℚ k, NumberField K ∧
    ∃ P : AlgebraicTensorCoordinates k C, P.DefinedOver K :=
  MultifusionCategory.exists_numberField_coordinates k C

example (F : C ⥤ D) [F.Additive] [F.Linear k] (m : F.Monoidal) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧
      ∃ (P : AlgebraicTensorCoordinates k C) (Q : AlgebraicTensorCoordinates k D)
        (H : ImageFrames k F) (n : F.Monoidal),
        P.DefinedOver K ∧ Q.DefinedOver K ∧ TensorFunctorDefinedOver P Q F H n K ∧
        ∃ e : F ≅ F, Compatible (tensorator F m) (tensorator F n) e :=
  exists_numberField_tensorFunctor k F m

#print axioms CatLib.Affine.Parameters.Regular.of_separating
#print axioms TensorGauge.pentagon
#print axioms regular_pentagon
#print axioms TensorGauge.regular
#print axioms TensorGauge.surjective_differential
#print axioms TensorGauge.exists_numberField_cochain
#print axioms AlgebraicFrame.nonempty
#print axioms AlgebraicFrame.Defined.tensor
#print axioms AlgebraicFrame.spanning
#print axioms AlgebraicFrame.separate
#print axioms spanning_algebraicTriple
#print axioms specialize_pentagon
#print axioms exists_algebraic_gauge
#print axioms AlgebraicFrame.defined_of_injective
#print axioms AlgebraicFrame.exists_defined_iso
#print axioms TensorGauge.unitors
#print axioms exists_algebraic_unitors
#print axioms MultifusionCategory.exists_algebraic_coordinates
#print axioms AlgebraicTensorCoordinates.eventually_definedOver
#print axioms MultifusionCategory.exists_numberField_coordinates
#print axioms AlgebraicFrame.Defined.map
#print axioms spanning_algebraicPair
#print axioms algebraicCoefficients_associativityForm
#print axioms exists_algebraic_tensorator
#print axioms algebraic_unit_comparison
#print axioms eventually_tensorFunctorDefinedOver
#print axioms exists_numberField_tensorFunctor
