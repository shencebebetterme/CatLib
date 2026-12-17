/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:41:31 +08:00
-/
import CatLib.TensorCategory.Module.RelativeDeligneDominance
import CatLib.TensorCategory.Module.RelativeDeligneRegular

/-! # Dominance of the balanced exterior product, over an arbitrary field -/

open CategoryTheory MonoidalCategory CatLib
namespace TestRelativeDeligneDominance
universe u
variable {k : Type u} [Field k] {P : Type (u+1)} [Category.{u} P]

section
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalRightAction C M] [MonoidalLeftAction C N] [Abelian M] [Abelian N]
    [Linear k M] [Linear k N]

example [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{u,u+1} (C := C) (M := M) (N := N) (P := P) k)
    (X : P) [Simple X] [Projective X] [Injective X] :
    ∃ m n, Nonempty (Retract X (T.tensor.obj.toFunctor.obj (m,n))) :=
  T.exists_retract_simple_of_projective_injective X

example [FusionCategory k P]
    (T : RelativeDeligneTensorProduct.{u,u+1} (C := C) (M := M) (N := N) (P := P) k)
    (X : P) [Simple X] :
    ∃ m n, Nonempty (Retract X (T.tensor.obj.toFunctor.obj (m,n))) :=
  T.exists_retract_simple X

/-- A simple unit splits off some pure tensor, independently of the
actions on the two source categories. -/
theorem unit_retract [FusionCategory k P]
    (T : RelativeDeligneTensorProduct.{u,u+1} (C := C) (M := M) (N := N) (P := P) k) :
    ∃ m n, Nonempty (Retract (𝟙_ P) (T.tensor.obj.toFunctor.obj (m,n))) := by
  let := FusionCategory.simpleUnit (C := P) k
  exact T.exists_retract_simple (𝟙_ P)

end

/-- The regular product `P ⊠_P P ≃ P` specializes the exterior tensor to
the given tensor product of the fusion category. -/
example [FusionCategory k P] (X : P) [Simple X] :
    ∃ Y Z : P, Nonempty (Retract X (Y ⊗ Z)) := by
  let T : RelativeDeligneTensorProduct.{u,u+1} (C := P) (M := P) (N := P) (P := P) k :=
    RelativeDeligneTensorProduct.regularSelf k P
  exact T.exists_retract_simple X

#print axioms linearCoyoneda_preservesFiniteColimits_of_projective
#print axioms RelativeDeligneTensorProduct.natTrans_ext
#print axioms RelativeDeligneTensorProduct.hom_ext_projective
#print axioms RelativeDeligneTensorProduct.exists_retract_simple_of_projective_injective
#print axioms RelativeDeligneTensorProduct.exists_retract_simple_of_semisimple
#print axioms RelativeDeligneTensorProduct.exists_retract_simple
#print axioms unit_retract

end TestRelativeDeligneDominance
