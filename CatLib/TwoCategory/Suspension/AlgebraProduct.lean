/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:32:28 +08:00
-/
module

public import CatLib.TwoCategory.Suspension.RelativeTensor
public import CatLib.TwoCategory.Suspension.ModuleBiequivalence

/-! # Tensor products of algebra presentations in the suspension

The product of two presentations in the completed delooping represents
the relative Deligne tensor product of the two corresponding module
categories. The comparison takes this algebra presentation to the target
of the balanced pairing by definition.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Bicategory.SeparableMonad

open CatLib CatLib.TwoCategory.Suspension MonoidalCategory CategoryTheory.MonObj
open scoped CatLib.LeftActionModules.Braided
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (P Q : SeparableMonad (MonoidalDelooping C))

/-- Tensor the two separable algebras and return to the completed delooping. -/
def tensorPresentation : SeparableMonad (MonoidalDelooping C) :=
  ofAlgebra (P.algebra ⊗ Q.algebra)
    (P.isSeparableAlgebra_algebra.tensor Q.isSeparableAlgebra_algebra)

@[simp] theorem algebra_tensorPresentation :
    (tensorPresentation P Q).algebra = P.algebra ⊗ Q.algebra := rfl

theorem tensorPresentation_one :
    η[(tensorPresentation P Q).algebra.X] =
      (λ_ (𝟙_ C)).inv ≫ (η[P.algebra.X] ⊗ₘ η[Q.algebra.X]) := rfl

theorem tensorPresentation_mul :
    μ[(tensorPresentation P Q).algebra.X] =
      tensorμ P.algebra.X Q.algebra.X P.algebra.X Q.algebra.X ≫
        (μ[P.algebra.X] ⊗ₘ μ[Q.algebra.X]) := rfl

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [AdmitsMultifusion k C]

/-- The relative product of the actual module categories of two
separable monads is the module category of their braided product. -/
def relativeProduct :
    letI := modAbelian k P.isSeparableAlgebra_algebra
    letI := modAbelian k Q.isSeparableAlgebra_algebra
    letI := modAbelian k (tensorPresentation P Q).isSeparableAlgebra_algebra
    letI := LeftActionModules.leftFromRight C (leftModObj k Q).carrier
    RelativeDeligneTensorProduct (C := C) (M := (leftModObj k P).carrier)
      (N := (leftModObj k Q).carrier) (P := (leftModObj k (tensorPresentation P Q)).carrier) k :=
  relative k P.isSeparableAlgebra_algebra Q.isSeparableAlgebra_algebra

/-- The universal bifunctor has the ordinary tensor as its underlying pairing. -/
theorem relativeProduct_obj (X : Mod C P.algebra.X) (Y : Mod C Q.algebra.X) :
    letI := modAbelian k P.isSeparableAlgebra_algebra
    letI := modAbelian k Q.isSeparableAlgebra_algebra
    letI := modAbelian k (tensorPresentation P Q).isSeparableAlgebra_algebra
    letI := LeftActionModules.leftFromRight C (leftModObj k Q).carrier
    ((relativeProduct P Q k).tensor.obj.toFunctor.obj (X,Y)).X = X.X ⊗ Y.X := rfl

end CategoryTheory.Bicategory.SeparableMonad
