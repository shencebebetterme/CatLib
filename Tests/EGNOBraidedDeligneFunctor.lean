/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:17:22 +08:00
-/
import CatLib.TensorCategory.Center.BraidedDeligneFunctor

noncomputable section
open CatLib CategoryTheory
open MonoidalCategory FusionCenter Limits
attribute [local instance] pairSourceBraiding

#print axioms DeligneTensorProduct.extend₂Iso
#print axioms DeligneTensorProduct.hom₃_ext
#print axioms DeligneTensorProduct.tensoratorOfExterior_app
#print axioms DeligneTensorProduct.tensoratorOfExterior_app_iso
#print axioms DeligneTensorProduct.monoidalOfExterior_isMonoidal
#print axioms DeligneTensorProduct.braidedOfExterior
#print axioms FusionCenter.centerLiftPositive
#print axioms FusionCenter.centerLiftNegative
#print axioms FusionCenter.centerLiftBraided
#print axioms FusionCenter.centerLiftIso_isMonoidal
#print axioms FusionCenter.centerLift_isTensorFunctor

universe u v
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [MultitensorCategory k C]
    [BraidedCategory C] {P : Type*} [Category* P] [MultitensorCategory k P] [BraidedCategory P]
    (T : DeligneTensorProduct.{v,max u v} k C C P) [T.tensor.obj.Braided]

example : (centerLift k C T).Braided := centerLiftBraided k C T

example : (Prod.sectL C (𝟙_ C) ⋙ T.tensor.obj) ⋙ centerLift k C T ≅ Center.ofBraided C :=
  centerLiftPositive k C T

example : (Prod.sectR (𝟙_ C) C ⋙ T.tensor.obj) ⋙ centerLift k C T ≅ reverseBraided (A := C) :=
  centerLiftNegative k C T

example : (reverseBraided (A := C)).FullyFaithful :=
  @centerOfBraidedFullyFaithful C _ _ (reverseBraiding C)
