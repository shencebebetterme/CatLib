/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:00:04 +08:00
-/
import CatLib.TensorCategory.Center.FactorizableCenter

open CatLib CategoryTheory
open CatLib.InternalHochschild CatLib.InternalHochschild.RegularEnvelopingAction
open CatLib.FusionCenter
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1))
    [Category.{u} C] [FiniteTensorCategory k C]

example {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (A : DeligneTensorProduct.{u,u+1} k (Center C) (Center C) P) :
    letI := CentralEnd.finiteTensor k C
    (centerLift k (Center C) A).IsEquivalence :=
  isFactorizable_center k C A

example :
    letI := CentralEnd.finiteTensor k C
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : FiniteTensorCategory k P)
      (A : DeligneTensorProduct.{u,u+1} k (Center C) (Center C) P),
      Nonempty A.tensor.obj.Monoidal ∧ (centerLift k (Center C) A).IsEquivalence :=
  exists_factorizable_center k C

#print axioms exists_finiteAbelianDeligne
#print axioms exists_finiteTensorDeligne
#print axioms DeligneTensorProduct.swap
#print axioms orderedPairIso
#print axioms SandwichLineator.left_compatible
#print axioms SandwichLineator.right_compatible
#print axioms translation_crossing
#print axioms translationBimoduleIso
#print axioms leftBimoduleIso
#print axioms rightBimoduleIso
#print axioms centerTranslation_crossing
#print axioms centerTranslation_left
#print axioms centerTranslation_right
#print axioms transport_positive
#print axioms transport_negative
#print axioms negativeSection
#print axioms positiveSection
#print axioms regularCenterComparison_isEquivalence
#print axioms regularPairIso
#print axioms isFactorizable_orderedProduct
#print axioms isFactorizable_center
#print axioms exists_factorizable_center
