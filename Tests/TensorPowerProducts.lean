/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:21:03 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Evaluation on two consecutive parts of an input tuple -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open TensorNerve Cosimplicial.Tangent
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] (R : Type*) [CommRing R] [Preadditive D] [Linear R D]
  [MonoidalPreadditive D] [MonoidalLinear R D]

example {m n k : ℕ} (p : m+n=k) (x : End (power F m)) (y : End (power F n)) (W : Fin k → C) :
    (concatenate F p W).hom ≫ (cup (powerAlgebra F R) p x y : End (power F k)).asHom.app W =
      (x.asHom.app (initialPart p W) ⊗ₘ y.asHom.app (finalPart p W)) ≫ (concatenate F p W).hom :=
  cup_tensor F p R x y W

example (x y : H (powerAlgebra F R) 1) :
    cupH _ rfl x y + cupH _ rfl y x = 0 := skew (one_commutative F R) x y

#print axioms TensorNerve.combine
#print axioms TensorNerve.cup_hom
#print axioms TensorNerve.dividePower
#print axioms TensorNerve.cup_power_app
#print axioms TensorNerve.part_blocks
#print axioms TensorNerve.concatenate
#print axioms TensorNerve.cup_tensor
#print axioms Cosimplicial.Tangent.AlgebraIso
#print axioms Cosimplicial.Tangent.AlgebraIso.differential
#print axioms Cosimplicial.Tangent.AlgebraIso.product
#print axioms Cosimplicial.Tangent.AlgebraIso.cohomology
#print axioms Cosimplicial.Tangent.AlgebraIso.cohomology_cls
#print axioms Cosimplicial.Tangent.AlgebraIso.cohomology_one
#print axioms Cosimplicial.Tangent.AlgebraIso.cohomology_cup
#print axioms TensorNerve.algebraCoordinates
#print axioms TensorNerve.powerCohomology
#print axioms TensorNerve.powerCohomology_cup
